#!/usr/bin/env python3
"""Pocket Slicer LAN server.

Serves the Pocket Slicer page to phones on your network and sends sliced
G-code straight to an Elegoo Centauri Carbon (SDCP, firmware 1.x) on the
same network: upload over HTTP to port 3030, then start over its WebSocket.
Also sends to a Neptune 4 series printer through its Moonraker API.

Standard library only. Run:  python3 pocket_slicer.py --port 8765 --printer 192.168.1.50
"""
import argparse, base64, io, math, xml.etree.ElementTree as ET, zipfile, urllib.parse, urllib.request, hashlib, http.client, ipaddress, json, os, plistlib, re, shutil, socket, ssl, struct, subprocess, sys, threading, time, uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

PAGE_B64 = "__PAGE__"
BUILD = "__BUILD__"
ICONS = {"/icon-192.png": "__ICON192__", "/icon-512.png": "__ICON512__", "/apple-touch-icon.png": "__ICON180__"}
MANIFEST = json.dumps({
    "name": "Pocket Slicer", "short_name": "Slicer", "id": "/", "start_url": "/", "scope": "/",
    "display": "standalone", "orientation": "portrait", "background_color": "#04140d", "theme_color": "#00a86b",
    "description": "Slice and print on your Elegoo printers from your phone.",
    "icons": [{"src": "/icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "any maskable"},
              {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "any maskable"}]})
SW = """const C = 'pocket-slicer';
self.addEventListener('install', () => self.skipWaiting());
self.addEventListener('activate', e => e.waitUntil(self.clients.claim()));
self.addEventListener('fetch', e => {
  const u = new URL(e.request.url);
  if (e.request.method !== 'GET' || u.origin !== location.origin || u.pathname.startsWith('/api/')) return;
  e.respondWith(fetch(e.request).then(r => { const c = r.clone(); caches.open(C).then(x => x.put(e.request, c)); return r; })
    .catch(() => caches.match(e.request)));
});
"""
UPDATE_URL = "https://raw.githubusercontent.com/stlth77-s/pocket-slicer/main/pocket_slicer.py"
CHUNK = 1024 * 1024
IDLE_CODES = {0, 8, 9, 19, 20, 21, 22}          # PrintInfo.Status values with no job holding the printer
STATUS_NAMES = {0: "idle", 1: "homing", 5: "pausing", 6: "paused", 7: "stopping", 8: "stopped", 9: "finished",
                10: "checking file", 11: "checking printer", 12: "resuming", 13: "printing", 14: "error",
                15: "auto-leveling", 16: "preheating", 17: "resonance test", 18: "starting print",
                19: "idle", 20: "idle", 21: "idle", 22: "idle"}
print_lock = threading.Lock()
mid_cache = {}


def log(*a):
    print(time.strftime("%H:%M:%S"), *a, flush=True)


class PrinterError(Exception):
    pass


# ---------------------------------------------------------------- WebSocket client (RFC 6455, text frames)
class WS:
    def __init__(self, host, port=3030, path="/websocket", timeout=6):
        self.s = socket.create_connection((host, port), timeout=timeout)
        key = base64.b64encode(os.urandom(16)).decode()
        self.s.sendall((f"GET {path} HTTP/1.1\r\nHost: {host}:{port}\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
                        f"Sec-WebSocket-Key: {key}\r\nSec-WebSocket-Version: 13\r\n\r\n").encode())
        buf = b""
        while b"\r\n\r\n" not in buf:
            c = self.s.recv(4096)
            if not c:
                raise PrinterError("printer closed the connection")
            buf += c
        head, self.buf = buf.split(b"\r\n\r\n", 1)
        if b" 101" not in head.split(b"\r\n")[0]:
            raise PrinterError("printer refused the connection: " + head.split(b"\r\n")[0].decode(errors="replace")
                               + (" (too many apps connected?)" if b"500" in head else ""))

    def _read(self, n):
        while len(self.buf) < n:
            c = self.s.recv(65536)
            if not c:
                raise PrinterError("printer closed the connection")
            self.buf += c
        d, self.buf = self.buf[:n], self.buf[n:]
        return d

    def send(self, text):
        p = text.encode()
        h = bytearray([0x81])
        n = len(p)
        if n < 126:
            h.append(0x80 | n)
        elif n < 65536:
            h.append(0x80 | 126); h += struct.pack(">H", n)
        else:
            h.append(0x80 | 127); h += struct.pack(">Q", n)
        m = os.urandom(4)
        self.s.sendall(bytes(h) + m + bytes(b ^ m[i % 4] for i, b in enumerate(p)))

    def _ctrl(self, op, payload):
        m = os.urandom(4)
        self.s.sendall(bytes([0x80 | op, 0x80 | len(payload)]) + m + bytes(b ^ m[i % 4] for i, b in enumerate(payload)))

    def recv(self, timeout):
        """Return one text message, or None on timeout."""
        self.s.settimeout(timeout)
        msg = b""
        try:
            while True:
                b0, b1 = self._read(2)
                op, n = b0 & 0x0F, b1 & 0x7F
                if n == 126:
                    n = struct.unpack(">H", self._read(2))[0]
                elif n == 127:
                    n = struct.unpack(">Q", self._read(8))[0]
                mask = self._read(4) if b1 & 0x80 else None
                p = self._read(n)
                if mask:
                    p = bytes(b ^ mask[i % 4] for i, b in enumerate(p))
                if op == 8:
                    raise PrinterError("printer closed the connection")
                if op == 9:
                    self._ctrl(10, p); continue
                if op in (0, 1, 2):
                    msg += p
                    if b0 & 0x80:
                        return msg.decode(errors="replace")
        except socket.timeout:
            return None

    def close(self):
        try:
            self._ctrl(8, b"")
            self.s.close()
        except OSError:
            pass


# ---------------------------------------------------------------- SDCP session
class Printer:
    def __init__(self, ip):
        self.ip, self.mid, self.status, self.responses = ip, mid_cache.get(ip), None, {}
        try:
            self.ws = WS(ip)
        except (OSError, PrinterError) as e:
            raise PrinterError(f"Could not reach the printer at {ip}. Is it on and on this network? ({e})")

    def _handle(self, raw):
        i = raw.find("{")
        if i < 0:
            return
        try:
            o = json.loads(raw[i:])
        except ValueError:
            return
        if not isinstance(o, dict):
            return
        d = o.get("Data") if isinstance(o.get("Data"), dict) else {}
        topic = o.get("Topic") or ""
        for cand in (o.get("MainboardID"), d.get("MainboardID"),
                     (o.get("Attributes") or {}).get("MainboardID") if isinstance(o.get("Attributes"), dict) else None,
                     (d.get("Attributes") or {}).get("MainboardID") if isinstance(d.get("Attributes"), dict) else None):
            if cand and not self.mid:
                self.mid = str(cand); mid_cache[self.ip] = self.mid
        if "status" in topic or "Status" in o or "Status" in d:
            st = o.get("Status") if isinstance(o.get("Status"), dict) else d.get("Status")
            if isinstance(st, dict):
                self.status = st
        if "response" in topic and d.get("RequestID"):
            self.responses[d["RequestID"]] = d.get("Data") if isinstance(d.get("Data"), dict) else {}

    def pump(self, until, timeout):
        end = time.time() + timeout
        while not until() and time.time() < end:
            m = self.ws.recv(max(0.05, end - time.time()))
            if m:
                self._handle(m)
        return until()

    def find_mainboard(self):
        if self.mid:
            return
        self.pump(lambda: self.mid, 2.5)          # printer pushes Attributes on connect when idle/printing
        if self.mid:
            return
        u = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        u.settimeout(1.0)
        try:
            for _ in range(4):
                u.sendto(b"M99999", (self.ip, 3000))
                try:
                    data, _ = u.recvfrom(65536)
                    o = json.loads(data.decode(errors="replace"))
                    mid = (o.get("Data") or {}).get("MainboardID") or o.get("MainboardID")
                    if mid:
                        self.mid = str(mid); mid_cache[self.ip] = self.mid
                        return
                except (socket.timeout, ValueError):
                    pass
        finally:
            u.close()
        raise PrinterError("The printer answered but did not say its ID. Wake it up (tap the screen) and try again.")

    def request(self, cmd, data=None, timeout=6):
        rid = uuid.uuid4().hex[:16]
        self.ws.send(json.dumps({"Id": self.mid, "Topic": f"sdcp/request/{self.mid}",
                                 "Data": {"Cmd": cmd, "Data": data or {}, "RequestID": rid, "MainboardID": self.mid,
                                          "TimeStamp": int(time.time() * 1000), "From": 1}}))
        if not self.pump(lambda: rid in self.responses, timeout):
            raise PrinterError(f"The printer did not answer command {cmd}.")
        return self.responses.pop(rid)

    def refresh(self, timeout=4):
        self.status = None
        self.request(0)
        self.pump(lambda: self.status is not None, timeout)
        return self.status

    def close(self):
        self.ws.close()


def summarize(st):
    if not st:
        return {"state": "unknown", "text": "Connected, but the printer sent no status."}
    pi = st.get("PrintInfo") or {}
    code = pi.get("Status")
    name = STATUS_NAMES.get(code, f"status {code}")
    noz, bed = st.get("TempOfNozzle"), st.get("TempOfHotbed")
    temps = lambda: (f" Nozzle {round(noz[1] if isinstance(noz, list) else noz)}°C, bed {round(bed[1] if isinstance(bed, list) else bed)}°C."
                     if noz is not None and bed is not None else "")
    try:
        t = temps()
    except (TypeError, IndexError):
        t = ""
    idle = code in IDLE_CODES or code is None
    if idle:
        return {"state": "idle", "busy": False, "text": "Ready to print." + t}
    prog = pi.get("Progress")
    left = ""
    try:
        s = max(0, float(pi.get("TotalTicks", 0)) - float(pi.get("CurrentTicks", 0)))
        if s:
            left = f", about {int(s // 3600)}h {int(s % 3600 // 60)}m left" if s >= 3600 else f", about {int(s // 60)}m left"
    except (TypeError, ValueError):
        pass
    return {"state": name, "busy": True, "file": pi.get("Filename"), "progress": prog,
            "text": "Busy: " + name + (f" {pi['Filename']}" if pi.get("Filename") else "") + (f", {prog}%" if prog and name == "printing" else "") + left + "." + t}


def upload(ip, name, data, progress=None):
    md5 = hashlib.md5(data).hexdigest()
    uid = uuid.uuid4().hex
    total = len(data)
    for off in range(0, total, CHUNK):
        chunk = data[off:off + CHUNK]
        b = uuid.uuid4().hex
        parts = []
        for k, v in (("Check", "1"), ("S-File-MD5", md5), ("Offset", str(off)), ("Uuid", uid), ("TotalSize", str(total))):
            parts.append(f'--{b}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n'.encode())
        parts.append(f'--{b}\r\nContent-Disposition: form-data; name="File"; filename="{name}"\r\n'
                     f'Content-Type: application/octet-stream\r\n\r\n'.encode() + chunk + b"\r\n")
        parts.append(f"--{b}--\r\n".encode())
        body = b"".join(parts)
        c = http.client.HTTPConnection(ip, 3030, timeout=90)
        try:
            c.request("POST", "/uploadFile/upload", body, {"Content-Type": f"multipart/form-data; boundary={b}",
                                                           "Content-Length": str(len(body))})
            r = c.getresponse()
            text = r.read().decode(errors="replace")
        except OSError as e:
            raise PrinterError(f"Upload failed: {e}")
        finally:
            c.close()
        if r.status != 200:
            raise PrinterError(f"Upload refused at byte {off} (HTTP {r.status}).")
        try:
            code = json.loads(text).get("code")
        except ValueError:
            code = None
        if code != "000000":
            raise PrinterError(f"Upload refused at byte {off}: {text[:160]}")
        log(f"uploaded {min(total, off + CHUNK)}/{total}")


def private_ip(s):
    try:
        a = ipaddress.ip_address(s)
        return a.version == 4 and a.is_private and not a.is_loopback
    except ValueError:
        return False


def do_status(ip):
    p = Printer(ip)
    try:
        p.find_mainboard()
        return {"ok": True, **summarize(p.refresh())}
    finally:
        p.close()


def do_print(ip, name, data, start):
    if not print_lock.acquire(blocking=False):
        return {"ok": False, "message": "Another job is being sent right now. Wait a moment."}
    try:
        p = Printer(ip)
        try:
            p.find_mainboard()
            s = summarize(p.refresh())
            if s.get("busy"):
                return {"ok": False, "message": "Not sent. The printer is " + s["text"][6:]}
        finally:
            p.close()                      # keep the control socket closed while uploading
        log(f"uploading {name} ({len(data)} bytes) to {ip}")
        upload(ip, name, data)
        if not start:
            return {"ok": True, "message": f"Sent {name} to the printer. Start it from the printer screen when ready."}
        time.sleep(1.5)                     # firmware needs a moment to close the file
        p = Printer(ip)
        try:
            p.find_mainboard()
            ack = p.request(128, {"Filename": name, "StartLayer": 0, "Calibration_switch": 0, "PrintPlatformType": 0,
                                  "Tlp_Switch": 0, "slot_map": [], "path_prefix": "/local"}, timeout=10).get("Ack")
            if ack not in (0, None):
                why = {1: "the printer is busy", 2: "the printer could not find the file", 3: "the file check failed",
                       4: "the printer could not read the file", 5: "the file format was refused",
                       6: "the file is for a different printer model"}.get(ack, f"error code {ack}")
                return {"ok": False, "message": f"Uploaded {name}, but the print did not start: {why}."}
            end = time.time() + 30
            while time.time() < end:
                st = p.refresh()
                pi = (st or {}).get("PrintInfo") or {}
                if pi.get("Status") not in IDLE_CODES and pi.get("Status") is not None and name in str(pi.get("Filename") or ""):
                    return {"ok": True, "message": f"Printing {name}. The printer is {STATUS_NAMES.get(pi.get('Status'), 'starting')} now."}
                if pi.get("Status") == 14:
                    return {"ok": False, "message": "The printer reported an error while starting. Check its screen."}
                time.sleep(2)
            return {"ok": True, "message": f"Sent {name} and asked the printer to start. It has not confirmed yet, so check its screen."}
        finally:
            p.close()
    except PrinterError as e:
        return {"ok": False, "message": str(e)}
    finally:
        print_lock.release()


# ---------------------------------------------------------------- Moonraker (Neptune 4 series, Klipper)
mr_port = {}


def mr_call(ip, method, path, body=None, headers=None, timeout=15):
    ports = [mr_port[ip]] if ip in mr_port else [7125, 80]
    last = None
    for port in ports:
        c = http.client.HTTPConnection(ip, port, timeout=timeout)
        try:
            c.request(method, path, body, headers or {})
            r = c.getresponse()
            text = r.read().decode(errors="replace")
            try:
                j = json.loads(text)
            except ValueError:
                last = f"port {port} did not answer like Moonraker"
                continue
            mr_port[ip] = port
            return r.status, j
        except OSError as e:
            last = str(e)
        finally:
            c.close()
    raise PrinterError(f"Could not reach the Neptune at {ip}. Is it on and on this network? ({last})")


def mr_state(ip):
    code, j = mr_call(ip, "GET", "/printer/objects/query?print_stats&virtual_sdcard&extruder&heater_bed")
    if code != 200 or "result" not in j:
        msg = ((j.get("error") or {}).get("message") if isinstance(j.get("error"), dict) else None) or f"HTTP {code}"
        raise PrinterError(f"The Neptune's Klipper is not ready: {msg}. Check the printer screen.")
    return j["result"]["status"]


def mr_summary(st):
    ps, vs = st.get("print_stats") or {}, st.get("virtual_sdcard") or {}
    state, fn = ps.get("state", "unknown"), ps.get("filename") or ""
    try:
        t = f" Nozzle {round(st['extruder']['temperature'])}°C, bed {round(st['heater_bed']['temperature'])}°C."
    except (KeyError, TypeError):
        t = ""
    if state in ("standby", "complete", "cancelled", "error"):
        return {"state": "idle", "busy": False, "text": "Ready to print." + t}
    prog = round((vs.get("progress") or 0) * 100)
    return {"state": state, "busy": True, "file": fn, "text": f"Busy: {state} {fn}" + (f", {prog}%" if state == "printing" else "") + "." + t}


def mr_print(ip, name, data, start):
    s = mr_summary(mr_state(ip))
    if s["busy"]:
        return {"ok": False, "message": "Not sent. The Neptune is " + s["text"][6:]}
    b = uuid.uuid4().hex
    body = b"".join([f'--{b}\r\nContent-Disposition: form-data; name="root"\r\n\r\ngcodes\r\n'.encode(),
                     f'--{b}\r\nContent-Disposition: form-data; name="print"\r\n\r\n{"true" if start else "false"}\r\n'.encode(),
                     f'--{b}\r\nContent-Disposition: form-data; name="file"; filename="{name}"\r\nContent-Type: application/octet-stream\r\n\r\n'.encode(),
                     data, f"\r\n--{b}--\r\n".encode()])
    log(f"uploading {name} ({len(data)} bytes) to Neptune {ip}")
    code, j = mr_call(ip, "POST", "/server/files/upload", body,
                      {"Content-Type": f"multipart/form-data; boundary={b}", "Content-Length": str(len(body))}, timeout=120)
    if code not in (200, 201):
        msg = (j.get("error") or {}).get("message") if isinstance(j.get("error"), dict) else j
        return {"ok": False, "message": f"The Neptune refused the upload: {msg}"}
    if not start:
        return {"ok": True, "message": f"Sent {name} to the Neptune. Start it from the printer screen when ready."}
    end = time.time() + 20
    while time.time() < end:
        ps = mr_state(ip).get("print_stats") or {}
        if ps.get("state") == "printing" and name in (ps.get("filename") or ""):
            return {"ok": True, "message": f"Printing {name} on the Neptune."}
        if ps.get("state") == "error":
            return {"ok": False, "message": f"The Neptune reported an error: {ps.get('message') or 'check its screen'}."}
        time.sleep(1.5)
    started = j.get("print_started") if isinstance(j, dict) else None
    return {"ok": True, "message": f"Sent {name} and asked the Neptune to start" + ("." if started else ". It has not confirmed yet, so check its screen.")}



# ---------------------------------------------------------------- self-update
def fetch_update(url):
    """Newest pocket_slicer.py from GitHub if it differs from the running file, else None."""
    import urllib.request
    with urllib.request.urlopen(url + "?t=" + str(int(time.time())), timeout=30) as r:
        new = r.read()
    if new == open(os.path.abspath(sys.argv[0]), "rb").read():
        return None
    compile(new, "pocket_slicer.py", "exec")              # never swap in a broken file
    return new


def build_of(src):
    m = re.search(rb'^BUILD = "([^"]*)"', src, re.M)
    return m.group(1).decode() if m else "new version"


def install_update(new, wait=True):
    """Swap in the new file and restart in place. Returns False if a job is being sent and wait is False."""
    if not print_lock.acquire(blocking=wait):
        return False
    me = os.path.abspath(sys.argv[0])
    try:
        with open(me + ".new", "wb") as f:
            f.write(new)
        os.replace(me + ".new", me)
    except OSError:
        print_lock.release()
        raise
    log(f"Installing {build_of(new)} from GitHub. Restarting.")
    sys.stdout.flush()
    os.execv(sys.executable, [sys.executable] + sys.argv)


def updater(url, minutes):
    while True:
        time.sleep(minutes * 60)
        try:
            new = fetch_update(url)
            if new:
                install_update(new)
        except Exception as e:                             # offline, GitHub down, bad file: keep running
            log(f"update check skipped: {e}")


kept = {}                                                  # short-lived files for downloads: id -> (time, name, bytes)



# ---------------------------------------------------------------- HTTPS (Safari on iPhone and iPad insists on it)
def private_net(ip):
    """The private range that holds ip: the only addresses the home CA may sign for."""
    a = ipaddress.ip_address(ip)
    for n in ("192.168.0.0/16", "10.0.0.0/8", "172.16.0.0/12"):
        if a in ipaddress.ip_network(n):
            return ipaddress.ip_network(n)
    return ipaddress.ip_network(f"{ip}/24", strict=False)


def ensure_certs(d, host_ip):
    """Make a home CA (limited by name constraints to the home network) and a server certificate. Returns paths or None."""
    if not host_ip or not private_ip(host_ip):
        log("HTTPS off: add --host-ip with the server's address (e.g. 192.168.1.27) to turn it on.")
        return None
    if not shutil.which("openssl"):
        log("HTTPS off: the openssl tool is missing in this container.")
        return None
    try:
        os.makedirs(d, exist_ok=True)
        ca_key, ca_crt, key, crt = (os.path.join(d, n) for n in ("ca.key", "ca.crt", "server.key", "server.crt"))
        run = lambda *a: subprocess.run(["openssl", *a], check=True, capture_output=True, text=True)
        net = private_net(host_ip)
        if not (os.path.exists(ca_key) and os.path.exists(ca_crt)):
            run("req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-keyout", ca_key, "-out", ca_crt,
                "-days", "3650", "-subj", "/CN=Pocket Slicer home network/O=Pocket Slicer",
                "-addext", "basicConstraints=critical,CA:TRUE,pathlen:0", "-addext", "keyUsage=critical,keyCertSign,cRLSign",
                "-addext", f"nameConstraints=critical,permitted;IP:{net.network_address}/{net.netmask},permitted;DNS:local")
            os.chmod(ca_key, 0o600)
            for f in (key, crt):
                if os.path.exists(f):
                    os.remove(f)
            log("Made a new home certificate authority for HTTPS.")
        fresh = False
        if os.path.exists(crt):
            try:
                run("x509", "-in", crt, "-noout", "-checkend", str(30 * 86400))
                san = run("x509", "-in", crt, "-noout", "-ext", "subjectAltName").stdout
                fresh = f"IP Address:{host_ip}" in san
            except subprocess.CalledProcessError:
                fresh = False
        if not fresh:
            ext = os.path.join(d, "server.ext")
            with open(ext, "w") as f:
                f.write(f"basicConstraints=CA:FALSE\nkeyUsage=critical,digitalSignature\nextendedKeyUsage=serverAuth\n"
                        f"subjectAltName=IP:{host_ip},DNS:pocket-slicer.local\n")
            csr = os.path.join(d, "server.csr")
            run("req", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-keyout", key, "-out", csr,
                "-subj", "/CN=Pocket Slicer")
            run("x509", "-req", "-in", csr, "-CA", ca_crt, "-CAkey", ca_key, "-CAcreateserial", "-days", "800",
                "-sha256", "-extfile", ext, "-out", crt)
            os.chmod(key, 0o600)
            for f in (csr, ext):
                os.remove(f)
            log(f"Made an HTTPS certificate for {host_ip}, good for 800 days.")
        return {"ca": ca_crt, "key": key, "crt": crt}
    except (OSError, subprocess.CalledProcessError) as e:
        why = getattr(e, "stderr", "") or str(e)
        log(f"HTTPS off: could not make certificates in {d} ({why.strip()[:200]}). Is the folder read-only?")
        return None


def ca_profile(ca_path):
    """Apple configuration profile that installs the home CA."""
    pem = open(ca_path).read()
    der = base64.b64decode("".join(l for l in pem.splitlines() if l and "CERTIFICATE" not in l))
    h = hashlib.sha256(der).hexdigest()
    u1, u2 = (str(uuid.UUID(h[i:i + 32])).upper() for i in (0, 32))
    return plistlib.dumps({
        "PayloadContent": [{"PayloadCertificateFileName": "pocket-slicer-ca.cer", "PayloadContent": der,
                            "PayloadDescription": "Lets this device open Pocket Slicer on the home server securely.",
                            "PayloadDisplayName": "Pocket Slicer home network", "PayloadIdentifier": "local.pocketslicer.ca.cert",
                            "PayloadType": "com.apple.security.root", "PayloadUUID": u1, "PayloadVersion": 1}],
        "PayloadDescription": "Trust for the Pocket Slicer app on your home server. It only covers home-network addresses.",
        "PayloadDisplayName": "Pocket Slicer", "PayloadIdentifier": "local.pocketslicer.ca", "PayloadOrganization": "Pocket Slicer",
        "PayloadRemovalDisallowed": False, "PayloadType": "Configuration", "PayloadUUID": u2, "PayloadVersion": 1})


class DualServer(ThreadingHTTPServer):
    """Plain HTTP and HTTPS on one port: a TLS handshake starts with byte 0x16."""
    ssl_ctx = None
    certs = None

    def finish_request(self, request, client_address):
        conn = request
        if self.ssl_ctx:
            try:
                request.settimeout(15)
                if request.recv(1, socket.MSG_PEEK) == b"\x16":
                    conn = self.ssl_ctx.wrap_socket(request, server_side=True)
                conn.settimeout(120)
            except (OSError, ssl.SSLError):
                return
        try:
            self.RequestHandlerClass(conn, client_address, self)
        finally:
            if conn is not request:
                try:
                    conn.close()
                except OSError:
                    pass


# ---------------------------------------------------------------- Printables search (their site's own GraphQL; search and details need no sign-in)
PRINTABLES_API = os.environ.get("PRINTABLES_API", "https://api.printables.com/graphql/")
MEDIA = "https://media.printables.com/"
DEFAULT_BLOCKED = ["nsfw", "sexy", "nude", "naked", "boob", "penis", "gun", "guns", "pistol", "rifle", "ar15", "ar-15", "glock", "ammo",
                   "ammunition", "silencer", "suppressor", "weapon", "knife", "knives", "blade", "dagger", "switchblade", "brass knuckle",
                   "drug", "weed", "bong", "pipe", "vape", "skull mask"]
FILTER = {"re": None}


def set_filter(words):
    words = [w.strip() for w in words if w and w.strip()]
    FILTER["re"] = re.compile(r"\b(" + "|".join(re.escape(w) for w in words) + r")\b", re.I) if words else None


set_filter(DEFAULT_BLOCKED)


def printables(query, variables):
    req = urllib.request.Request(PRINTABLES_API, json.dumps({"query": query, "variables": variables}).encode(),
                                 {"Content-Type": "application/json", "User-Agent": "PocketSlicer/1 (home use)"})
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            j = json.loads(r.read())
    except Exception as e:
        raise PrinterError(f"Could not reach Printables: {e}")
    if j.get("errors") and not j.get("data"):
        raise PrinterError("Printables did not accept the search: " + str(j["errors"][0].get("message", ""))[:120])
    return j.get("data") or {}


def kid_ok(m):
    return (not m.get("nsfw") and not m.get("premium") and not (m.get("price") or 0)
            and not (FILTER["re"] and FILTER["re"].search((m.get("name") or "") + " " + (m.get("summary") or ""))))


# Easy mode: PLA and one part. Most makers don't fill in the material on Printables, so a model passes
# when its listed materials are all PLA or none are listed, and nothing in its name says it needs another
# filament or several colours. "One part" means one distinct model file (the .stl and .3mf of the same part count once).
NOT_PLA = re.compile(r"\b(tpu|tpe|flex(ible)? filament|petg|pet-g|abs|asa|nylon|pa-?cf|polycarbonate|resin|msla|sla|"
                     r"multi[- ]?(colou?r|material)|mmu|ams|cfs|[2-9][- ]?colou?rs?)\b", re.I)


def part_names(files):
    return {re.sub(r"\.(stl|3mf|obj|step|stp)$", "", (f.get("name") or "").strip(), flags=re.I).lower() for f in files or []} - {""}


def easy_ok(m):
    mats = [(x.get("name") or "") for x in m.get("materials") or []]
    if any("pla" not in x.lower() for x in mats):
        return False
    if NOT_PLA.search(m.get("name") or ""):
        return False
    return len(part_names(m.get("stls"))) == 1


def search_printables(q, offset=0, easy=False):
    items, total, off = [], 0, offset
    for _ in range(4 if easy else 1):        # easy mode throws most results away, so look a bit further
        d = printables("""query S($query: String!, $limit: Int, $offset: Int) {
          result: searchPrints2(query: $query, printType: print, limit: $limit, offset: $offset, ordering: best_match) {
            totalCount items { id name slug likesCount downloadCount premium price nsfw user { publicUsername } image { filePath }
              materials { name } stls { name } } } }""", {"query": q[:80], "limit": 36, "offset": off})
        res = d.get("result") or {}
        total, got = res.get("totalCount") or 0, res.get("items") or []
        off += 36
        items += [{"id": str(m["id"]), "name": m.get("name") or "", "author": (m.get("user") or {}).get("publicUsername") or "",
                   "likes": m.get("likesCount") or 0, "downloads": m.get("downloadCount") or 0,
                   "image": MEDIA + m["image"]["filePath"] if (m.get("image") or {}).get("filePath") else "",
                   "url": f"https://www.printables.com/model/{m['id']}-{m.get('slug') or ''}"}
                  for m in got if kid_ok(m) and (not easy or easy_ok(m))]
        if len(items) >= 18 or len(got) < 36 or off >= total:
            break
    return {"ok": True, "items": items, "total": total, "next": off}


def printables_model(mid):
    d = printables("""query M($id: ID!) { model: print(id: $id) {
        id name slug summary nsfw premium price user { publicUsername } license { name abbreviation }
        image { filePath } images { filePath } stls { id name fileSize } materials { name } } }""", {"id": mid})
    m = d.get("model")
    if not m or not kid_ok(m):
        raise PrinterError("That model is not available here.")
    return {"ok": True, "id": str(m["id"]), "name": m.get("name") or "", "summary": m.get("summary") or "",
            "author": (m.get("user") or {}).get("publicUsername") or "",
            "license": ((m.get("license") or {}).get("name") or ""),
            "images": [MEDIA + i["filePath"] for i in ([m.get("image")] + (m.get("images") or [])[:5]) if i and i.get("filePath")],
            "files": [{"name": f.get("name"), "size": f.get("fileSize")} for f in m.get("stls") or []],
            "materials": [x.get("name") or "" for x in m.get("materials") or []], "easy": easy_ok(m),
            "url": f"https://www.printables.com/model/{m['id']}-{m.get('slug') or ''}"}


# ---------------------------------------------------------------- the kids' library (a folder on the TrueNAS)
LIB = {"dir": "/app/library"}
lib_lock = threading.Lock()
SAFE = re.compile(r"[^A-Za-z0-9_. -]+")


def safe_name(n, default="model"):
    n = SAFE.sub("_", os.path.basename(n or "")).strip(" .")[:90]
    return n or default


def mdir(mid):
    if not re.fullmatch(r"[pu][0-9a-z]{1,40}", mid or ""):
        raise PrinterError("Unknown library item.")
    return os.path.join(LIB["dir"], mid)


def read_meta(mid):
    try:
        with open(os.path.join(mdir(mid), "meta.json")) as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def write_meta(mid, meta):
    p = os.path.join(mdir(mid), "meta.json")
    with open(p + ".tmp", "w") as f:
        json.dump(meta, f, indent=1)
    os.replace(p + ".tmp", p)


def threemf_to_stl(data):
    """Merge every printable object of a 3MF into one binary STL (build-item and component transforms applied)."""
    z = zipfile.ZipFile(io.BytesIO(data))
    ns = "{http://schemas.microsoft.com/3dmanufacturing/core/2015/02}"
    pns = "{http://schemas.microsoft.com/3dmanufacturing/production/2015/06}"
    roots, objs = {}, {}

    def load(path):
        path = path.lstrip("/")
        if path not in roots:
            roots[path] = ET.fromstring(z.read(path))
            for o in roots[path].iter(ns + "object"):
                objs[(path, o.get("id"))] = o
        return roots[path]

    main = next((n for n in z.namelist() if n.lower().endswith("3d/3dmodel.model")), None)
    if not main:
        raise PrinterError("That 3MF file has no model inside.")
    root = load(main)
    I = (1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0)

    def mat(s):
        if not s:
            return I
        v = [float(x) for x in s.split()]
        return tuple(v) if len(v) == 12 else I

    def mul(a, b):   # apply a then b (3MF row-vector convention)
        r = []
        for i in range(3):
            for j in range(3):
                r.append(sum(a[i * 3 + k] * b[k * 3 + j] for k in range(3)))
        for j in range(3):
            r.append(sum(a[9 + k] * b[k * 3 + j] for k in range(3)) + b[9 + j])
        return tuple(r)

    tris = []

    def emit(path, oid, m, depth=0):
        o = objs.get((path, oid))
        if o is None or depth > 8:
            return
        mesh = o.find(ns + "mesh")
        if mesh is not None:
            vs = [(float(v.get("x")), float(v.get("y")), float(v.get("z"))) for v in mesh.find(ns + "vertices")]
            tv = [(x * m[0] + y * m[3] + z * m[6] + m[9], x * m[1] + y * m[4] + z * m[7] + m[10], x * m[2] + y * m[5] + z * m[8] + m[11]) for x, y, z in vs]
            for t in mesh.find(ns + "triangles"):
                tris.append((tv[int(t.get("v1"))], tv[int(t.get("v2"))], tv[int(t.get("v3"))]))
        comps = o.find(ns + "components")
        if comps is not None:
            for c in comps:
                p = c.get(pns + "path") or path
                load(p.lstrip("/"))
                emit(p.lstrip("/"), c.get("objectid"), mul(mat(c.get("transform")), m), depth + 1)

    build = root.find(ns + "build")
    for item in (build if build is not None else []):
        if item.get("printable") == "0":
            continue
        p = (item.get(pns + "path") or main).lstrip("/")
        load(p)
        emit(p, item.get("objectid"), mat(item.get("transform")))
    if not tris:
        raise PrinterError("No printable shapes were found in that 3MF file.")
    out = bytearray(84); struct.pack_into("<I", out, 80, len(tris))
    for a, b, c in tris:
        out += struct.pack("<12fH", 0, 0, 0, *a, *b, *c, 0)
    return bytes(out)


def collect_models(name, data):
    """(filename, stl bytes) pairs from an upload: .stl, .3mf or a .zip of them."""
    low = name.lower()
    if low.endswith(".stl"):
        return [(safe_name(name), data)]
    if low.endswith(".3mf"):
        return [(safe_name(name[:-4]) + ".stl", threemf_to_stl(data))]
    if low.endswith(".zip"):
        out, total = [], 0
        z = zipfile.ZipFile(io.BytesIO(data))
        stls = {os.path.splitext(os.path.basename(i.filename))[0].lower() for i in z.infolist() if i.filename.lower().endswith(".stl")}
        for info in z.infolist():
            n = info.filename
            if info.is_dir() or "__MACOSX" in n or not n.lower().endswith((".stl", ".3mf")):
                continue
            if n.lower().endswith(".3mf") and os.path.splitext(os.path.basename(n))[0].lower() in stls:
                continue            # Printables zips often hold the same part as .stl and .3mf: keep one
            total += info.file_size
            if total > 400 * 1024 * 1024 or len(out) >= 40:
                break
            out += collect_models(os.path.basename(n), z.read(info))
        if not out:
            raise PrinterError("No STL or 3MF files were in that zip.")
        return out
    raise PrinterError("Add an .stl, .3mf or .zip file (the kind Printables gives you).")


def fetch_image(url):
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (PocketSlicer home server)", "Accept": "image/avif,image/webp,image/png,image/jpeg,*/*",
                                               "Referer": "https://www.printables.com/"})
    with urllib.request.urlopen(req, timeout=20) as r:
        return r.read(8 * 1024 * 1024)


def lib_add(filename, data, printables_id="", title="", image=""):
    items = collect_models(filename, data)
    with lib_lock:
        os.makedirs(LIB["dir"], exist_ok=True)
        mid = ("p" + printables_id) if re.fullmatch(r"\d{1,12}", printables_id or "") else "u" + uuid.uuid4().hex[:12]
        d = mdir(mid)
        os.makedirs(d, exist_ok=True)
        meta = read_meta(mid) or {"id": mid, "name": title or os.path.splitext(safe_name(filename))[0], "added": int(time.time()), "files": {}}
        if image.startswith(MEDIA) and not meta.get("image"):
            meta["image"] = image
        if mid.startswith("p") and not meta.get("url"):
            try:
                info = printables_model(printables_id)
                meta.update(name=info["name"], url=info["url"], author=info["author"], license=info["license"], materials=info["materials"])
                if info["images"]:
                    meta["image"] = info["images"][0]; meta["photo_v"] = 2
            except Exception as e:
                log(f"could not get Printables details for {printables_id}: {e}")
        if meta.get("image") and not meta.get("thumb"):
            try:
                img = fetch_image(meta["image"])
                if img[:3] == b"\xff\xd8\xff" or img[:8] == b"\x89PNG\r\n\x1a\n" or img[8:12] == b"WEBP":
                    with open(os.path.join(d, "thumb.jpg"), "wb") as f:
                        f.write(img)
                    meta["thumb"] = "thumb.jpg"
                else:
                    log(f"Printables picture for {mid} was not an image; the app will show it from Printables instead")
            except Exception as e:
                log(f"could not save the Printables picture for {mid} ({e}); the app will show it from Printables instead")
        added = []
        for n, b in items:
            base, k = n, 2
            while os.path.exists(os.path.join(d, n)) and open(os.path.join(d, n), "rb").read() != b:
                n = f"{os.path.splitext(base)[0]}_{k}.stl"; k += 1
            with open(os.path.join(d, n), "wb") as f:
                f.write(b)
            meta["files"].setdefault(n, {"size": len(b)})
            added.append(n)
        write_meta(mid, meta)
    log(f"library: added {len(added)} file(s) to {meta['name']}")
    return {"ok": True, "id": mid, "files": added, "name": meta["name"]}


def lib_add_file(mid, filename, data):
    """Add one STL (a plate made from the item's parts) to an existing print in the library."""
    if not filename.lower().endswith(".stl") or len(data) < 84:
        raise PrinterError("That is not an STL file.")
    with lib_lock:
        meta = read_meta(mid)
        if not meta:
            raise PrinterError("That print is not in the library any more.")
        d, base, n, k = mdir(mid), safe_name(filename), safe_name(filename), 2
        while os.path.exists(os.path.join(d, n)):
            n = f"{os.path.splitext(base)[0]}_{k}.stl"; k += 1
        with open(os.path.join(d, n), "wb") as f:
            f.write(data)
        meta["files"][n] = {"size": len(data)}
        write_meta(mid, meta)
    log(f"library: added plate {n} to {meta['name']}")
    return {"ok": True, "id": mid, "file": n}


backfilled = set()


def backfill(mid):
    """Get the Printables photo for a model added before photos were kept."""
    try:
        info = printables_model(mid[1:])
        with lib_lock:
            meta = read_meta(mid)
            if not meta or not info["images"]:
                return
            meta["image"] = info["images"][0]; meta["photo_v"] = 2
            meta.setdefault("author", info["author"]); meta.setdefault("url", info["url"])
            try:
                img = fetch_image(meta["image"])
                if img[:3] == b"\xff\xd8\xff" or img[:8] == b"\x89PNG\r\n\x1a\n" or img[8:12] == b"WEBP":
                    open(os.path.join(mdir(mid), "thumb.jpg"), "wb").write(img)
                    meta["thumb"] = "thumb.jpg"
            except Exception as e:
                log(f"could not save the Printables picture for {mid} ({e})")
            write_meta(mid, meta)
    except Exception as e:
        log(f"could not look up {mid} on Printables ({e})")


def lib_list():
    out = []
    if not os.path.isdir(LIB["dir"]):
        return out
    for mid in os.listdir(LIB["dir"]):
        meta = read_meta(mid) if re.fullmatch(r"[pu][0-9a-z]{1,40}", mid) else None
        if not meta:
            continue
        d = mdir(mid)
        if mid.startswith("p") and not meta.get("thumb") and meta.get("photo_v") != 2 and mid not in backfilled:
            backfilled.add(mid)
            threading.Thread(target=backfill, args=(mid,), daemon=True).start()
        files = []
        for n in sorted(meta.get("files", {})):
            if not os.path.exists(os.path.join(d, n)):
                continue
            sliced = {}
            for pr in ("cc", "n4max", "n3pro"):
                j = os.path.join(d, "gcode", f"{n}.{pr}.json")
                if os.path.exists(j) and os.path.exists(j[:-5] + ".gcode"):
                    try:
                        sliced[pr] = json.load(open(j))
                    except ValueError:
                        pass
            files.append({"name": n, "sliced": sliced})
        if files:
            out.append({"id": mid, "name": meta.get("name"), "author": meta.get("author", ""), "url": meta.get("url", ""),
                        "thumb": meta.get("thumb") if meta.get("thumb") and os.path.exists(os.path.join(d, meta["thumb"])) else "",
                        "drawn": os.path.exists(os.path.join(d, "thumb.png")),
                        "image": meta.get("image", ""), "materials": meta.get("materials") or [],
                        "added": meta.get("added", 0), "files": files})
    out.sort(key=lambda m: -m["added"])
    return out


def lib_file(mid, name):
    n = safe_name(name)
    meta = read_meta(mid)
    if not meta or n not in meta.get("files", {}):
        raise PrinterError("That file is not in the library.")
    return os.path.join(mdir(mid), n)


def lib_save_gcode(mid, name, printer, data, info):
    if printer not in ("cc", "n4max", "n3pro"):
        raise PrinterError("Unknown printer.")
    p = lib_file(mid, name)
    g = os.path.join(os.path.dirname(p), "gcode")
    os.makedirs(g, exist_ok=True)
    base = os.path.join(g, f"{os.path.basename(p)}.{printer}")
    with open(base + ".gcode", "wb") as f:
        f.write(data)
    info = {k: info.get(k) for k in ("time", "grams", "layers", "settings")}
    info["sliced"] = int(time.time())
    with open(base + ".json", "w") as f:
        json.dump(info, f)
    return {"ok": True, **info}



# ---------------------------------------------------------------- settings: users, grown-up PIN, content filter, printer addresses
CFG = {"dir": "/app", "args": {}}
SET = {"users": [], "blocked": list(DEFAULT_BLOCKED), "printers": {}, "tokens": {}}
set_lock = threading.RLock()
PRIORITY = {1: "High", 2: "Normal", 3: "Low"}


def cfg_path(n):
    return os.path.join(CFG["dir"], n)


def save_json(path, obj):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path + ".tmp", "w") as f:
        json.dump(obj, f, indent=1)
    os.replace(path + ".tmp", path)


def load_settings():
    try:
        with open(cfg_path("settings.json")) as f:
            SET.update(json.load(f))
    except (OSError, ValueError):
        pass
    set_filter(SET.get("blocked") or [])


def save_settings():
    with set_lock:
        now = time.time()
        SET["tokens"] = {t: v for t, v in SET.get("tokens", {}).items() if v.get("exp", 0) > now}
        save_json(cfg_path("settings.json"), SET)
    set_filter(SET.get("blocked") or [])


def pin_hash(pin, salt=None):
    salt = salt or os.urandom(16).hex()
    return salt + "$" + hashlib.pbkdf2_hmac("sha256", pin.encode(), bytes.fromhex(salt), 120000).hex()


def pin_ok(pin, stored):
    try:
        salt = stored.split("$")[0]
        return hmac_eq(pin_hash(pin, salt), stored)
    except Exception:
        return False


def hmac_eq(a, b):
    import hmac
    return hmac.compare_digest(a.encode(), b.encode())


def user(uid):
    return next((u for u in SET["users"] if u["id"] == uid), None)


def admin_of(token):
    with set_lock:
        t = SET.get("tokens", {}).get(token or "")
        if not t or t.get("exp", 0) < time.time():
            return None
        u = user(t["user"])
        return u if u and u.get("admin") else None


def public_users():
    return [{k: u.get(k) for k in ("id", "name", "admin", "priority", "find", "print", "color", "easy")} for u in SET["users"]]


def printer_ip(pr):
    return (SET.get("printers") or {}).get(pr) or CFG["args"].get(pr) or ""


def settings_view(admin):
    v = {"ok": True, "setup": not any(u.get("admin") for u in SET["users"]), "users": public_users(),
         "printers": {p: printer_ip(p) for p in ("cc", "n4max")}}
    if admin:
        v.update(blocked=SET.get("blocked") or [], default_blocked=DEFAULT_BLOCKED, me=admin["id"],
                 meshy_set=bool(SET.get("meshy_key")), ai_kids=bool(SET.get("ai_kids")), scanner=scanner_alive())
    return v


def settings_update(admin, body):
    with set_lock:
        if "users" in body:
            old = {u["id"]: u for u in SET["users"]}
            users = []
            for u in body["users"][:30]:
                name = str(u.get("name") or "").strip()[:24]
                if not name:
                    continue
                uid = u.get("id") if u.get("id") in old else "u" + uuid.uuid4().hex[:8]
                nu = {"id": uid, "name": name, "admin": bool(u.get("admin")), "priority": min(3, max(1, int(u.get("priority") or 2))),
                      "find": bool(u.get("find", True)), "print": bool(u.get("print", True)), "color": str(u.get("color") or "")[:9],
                      "easy": u.get("easy") if u.get("easy") in ("off", "on", "always") else "off"}
                if uid in old and old[uid].get("pin"):
                    nu["pin"] = old[uid]["pin"]
                pin = str(u.get("newPin") or "")
                if pin:
                    if not re.fullmatch(r"\d{4,8}", pin):
                        raise PrinterError(f"{name}'s PIN must be 4 to 8 digits.")
                    nu["pin"] = pin_hash(pin)
                if nu["admin"] and not nu.get("pin"):
                    raise PrinterError(f"{name} needs a PIN to be a grown-up.")
                users.append(nu)
            if not any(u["admin"] and u["id"] == admin["id"] for u in users):
                raise PrinterError("You can't remove yourself or take away your own grown-up access.")
            SET["users"] = users
        if "blocked" in body:
            SET["blocked"] = [str(w).strip()[:40] for w in body["blocked"] if str(w).strip()][:300]
        if "meshy_key" in body and body["meshy_key"] is not None:
            k = str(body["meshy_key"]).strip()
            if k == "-":
                SET.pop("meshy_key", None)
            elif k:
                SET["meshy_key"] = k[:200]
        if "ai_kids" in body:
            SET["ai_kids"] = bool(body["ai_kids"])
        if "printers" in body:
            pr = {}
            for k in ("cc", "n4max"):
                ip = str((body["printers"] or {}).get(k) or "").strip()
                if ip and not private_ip(ip):
                    raise PrinterError(f"{ip} is not a home-network address.")
                pr[k] = ip
            SET["printers"] = pr
        save_settings()
    return settings_view(admin)


def login(uid, pin):
    with set_lock:
        u = user(uid)
        if not u or not u.get("admin") or not pin_ok(str(pin), u.get("pin", "")):
            time.sleep(1)
            raise PrinterError("That PIN is not right.")
        tok = uuid.uuid4().hex + uuid.uuid4().hex
        SET.setdefault("tokens", {})[tok] = {"user": uid, "exp": time.time() + 30 * 86400}
        save_settings()
    return {"ok": True, "token": tok, "user": uid}


def setup_admin(name, pin):
    with set_lock:
        if any(u.get("admin") for u in SET["users"]):
            raise PrinterError("A grown-up is already set up. Sign in instead.")
        if not str(name).strip() or not re.fullmatch(r"\d{4,8}", str(pin)):
            raise PrinterError("Enter your name and a PIN of 4 to 8 digits.")
        u = {"id": "u" + uuid.uuid4().hex[:8], "name": str(name).strip()[:24], "admin": True, "priority": 1, "find": True, "print": True,
             "color": "", "pin": pin_hash(str(pin))}
        SET["users"].append(u)
        save_settings()
    return login(u["id"], pin)


# ---------------------------------------------------------------- print queue: waits for a free printer, highest priority first
Q = {"jobs": [], "printers": {}}
q_lock = threading.RLock()
q_wake = threading.Event()
ACTIVE = ("queued", "sending", "printing")


def q_save():
    with q_lock:
        done = [j for j in Q["jobs"] if j["status"] not in ACTIVE]
        keep = [j for j in Q["jobs"] if j["status"] in ACTIVE] + done[-15:]
        for j in Q["jobs"]:
            if j not in keep and j.get("tmp"):
                try:
                    os.remove(j["tmp"])
                except OSError:
                    pass
        Q["jobs"] = keep
        save_json(cfg_path("queue/queue.json"), Q)


def q_load():
    try:
        with open(cfg_path("queue/queue.json")) as f:
            Q.update(json.load(f))
    except (OSError, ValueError):
        pass
    for j in Q["jobs"]:
        if j["status"] == "sending":          # restarted mid-send: try again
            j["status"] = "queued"


def pstate(pr):
    return Q["printers"].setdefault(pr, {"needs_clear": False, "text": "", "busy": None, "checked": 0, "current": None, "last": ""})


def q_order(j):
    return (j.get("priority", 2), j.get("created", 0))


def q_add(uid, pr, title, src_kind, src, gname):
    u = user(uid) if uid else None
    if SET["users"] and u and not u.get("print", True):
        raise PrinterError("Printing is turned off for you. Ask a grown-up.")
    if pr not in ("cc", "n4max"):
        raise PrinterError("That printer can't print over the network.")
    if not printer_ip(pr):
        raise PrinterError("The printer's address is not set. A grown-up can add it in Settings.")
    j = {"id": uuid.uuid4().hex[:10], "user": uid or "", "uname": (u or {}).get("name") or "Someone", "priority": (u or {}).get("priority", 2),
         "printer": pr, "title": title[:80], "gname": gname, "status": "queued", "msg": "Waiting for the printer", "created": time.time()}
    j[src_kind] = src
    with q_lock:
        Q["jobs"].append(j)
        q_save()
    q_wake.set()
    return j


def q_view():
    with q_lock:
        jobs = sorted([j for j in Q["jobs"] if j["status"] in ACTIVE], key=lambda j: (j["status"] != "printing", j["status"] != "sending") + q_order(j))
        recent = [j for j in Q["jobs"] if j["status"] not in ACTIVE][-5:][::-1]
        pick = lambda j: {k: j.get(k) for k in ("id", "uname", "user", "priority", "printer", "title", "status", "msg", "created", "started", "ended")}
        return {"ok": True, "jobs": [pick(j) for j in jobs], "recent": [pick(j) for j in recent],
                "printers": {p: {k: v for k, v in pstate(p).items() if k != "checked"} for p in ("cc", "n4max") if printer_ip(p)}}


def printer_status(pr, ip):
    if pr == "n4max":
        return mr_summary(mr_state(ip))
    p = Printer(ip)
    try:
        p.find_mainboard()
        return summarize(p.refresh())
    finally:
        p.close()


def q_tick():
    for pr in ("cc", "n4max"):
        ip = printer_ip(pr)
        with q_lock:
            ps = pstate(pr)
            mine = [j for j in Q["jobs"] if j["printer"] == pr and j["status"] in ACTIVE]
        if not ip or not mine:
            continue
        try:
            st = printer_status(pr, ip)
        except Exception as e:
            with q_lock:
                ps.update(text=f"Can't reach the printer ({str(e)[:80]})", busy=None, checked=time.time())
            continue
        with q_lock:
            ps.update(text=st.get("text", ""), busy=bool(st.get("busy")), checked=time.time())
            cur = next((j for j in mine if j["status"] == "printing"), None)
            if cur and not st.get("busy"):
                cur.update(status="done", msg="Finished", ended=time.time())
                ps.update(needs_clear=True, current=None, last=f"{cur['title']} ({cur['uname']})")
                q_save()
                continue
            if cur or st.get("busy") or ps.get("needs_clear"):
                continue
            waiting = sorted([j for j in mine if j["status"] == "queued"], key=q_order)
            if not waiting:
                continue
            job = waiting[0]
            job.update(status="sending", msg="Sending to the printer")
            q_save()
        try:
            data = open(job["tmp"] if job.get("tmp") else lib_gcode_path(*job["lib"], pr), "rb").read()
            r = mr_print(ip, job["gname"], data, True) if pr == "n4max" else do_print(ip, job["gname"], data, True)
        except Exception as e:
            r = {"ok": False, "message": str(e)}
        with q_lock:
            if r.get("ok"):
                job.update(status="printing", msg="Printing", started=time.time())
                ps.update(current=job["id"], busy=True, text="Printing " + job["title"])
            elif "Not sent" in (r.get("message") or "") or "Another job" in (r.get("message") or ""):
                job.update(status="queued", msg="Waiting for the printer")
            else:
                job.update(status="failed", msg=r.get("message") or "Could not start", ended=time.time())
            q_save()
        log(f"queue: {job['title']} for {job['uname']} on {pr}: {job['status']} {job['msg']}")


def q_worker():
    while True:
        q_wake.wait(12)
        q_wake.clear()
        try:
            q_tick()
        except Exception as e:
            log(f"queue error: {e}")


def lib_gcode_path(mid, name, pr):
    p = lib_file(mid, name)
    return os.path.join(os.path.dirname(p), "gcode", f"{os.path.basename(p)}.{pr}.gcode")


def lib_delete(mid):
    d = mdir(mid)
    if not os.path.isdir(d):
        raise PrinterError("Already gone.")
    with q_lock:
        if any(j.get("lib", [None])[0] == mid and j["status"] in ACTIVE for j in Q["jobs"]):
            raise PrinterError("It's in the print queue. Cancel that print first.")
    with lib_lock:
        shutil.rmtree(d)
    return {"ok": True}

# ---------------------------------------------------------------- scans: PLY reading and cleanup (pure Python, no numpy on the server)
PLY_T = {"char": "b", "int8": "b", "uchar": "B", "uint8": "B", "short": "h", "int16": "h", "ushort": "H", "uint16": "H",
         "int": "i", "int32": "i", "uint": "I", "uint32": "I", "float": "f", "float32": "f", "double": "d", "float64": "d"}


def read_ply(data):
    """Vertices [(x,y,z)] and triangles [(a,b,c)] from an ASCII or binary PLY."""
    end = data.find(b"end_header")
    if not data.startswith(b"ply") or end < 0:
        raise PrinterError("Not a PLY file.")
    head = data[:end].decode(errors="replace").splitlines()
    body = data[data.index(b"\n", end) + 1:]
    fmt, elems = "ascii", []
    for line in head:
        w = line.split()
        if not w:
            continue
        if w[0] == "format":
            fmt = w[1]
        elif w[0] == "element":
            elems.append([w[1], int(w[2]), []])
        elif w[0] == "property" and elems:
            elems[-1][2].append(("list", w[2], w[3], w[4]) if w[1] == "list" else ("one", w[1], w[2]))
    verts, faces = [], []
    if fmt == "ascii":
        toks = body.split()
        k = 0
        for name, n, props in elems:
            for _ in range(n):
                vals = {}
                for p in props:
                    if p[0] == "list":
                        c = int(toks[k]); k += 1
                        vals[p[3]] = [int(float(t)) for t in toks[k:k + c]]; k += c
                    else:
                        vals[p[2]] = float(toks[k]); k += 1
                if name == "vertex":
                    verts.append((vals["x"], vals["y"], vals["z"]))
                elif name == "face":
                    faces.append(vals.get("vertex_indices") or vals.get("vertex_index") or [])
    else:
        e = "<" if "little" in fmt else ">"
        off = 0
        for name, n, props in elems:
            if all(p[0] == "one" for p in props):
                rec = struct.Struct(e + "".join(PLY_T[p[1]] for p in props))
                names = [p[2] for p in props]
                if name == "vertex":
                    ix, iy, iz = names.index("x"), names.index("y"), names.index("z")
                    for t in rec.iter_unpack(body[off:off + rec.size * n]):
                        verts.append((t[ix], t[iy], t[iz]))
                off += rec.size * n
                continue
            for _ in range(n):
                vals = {}
                for p in props:
                    if p[0] == "list":
                        cs = struct.calcsize(PLY_T[p[1]]); c = struct.unpack_from(e + PLY_T[p[1]], body, off)[0]; off += cs
                        isz = struct.calcsize(PLY_T[p[2]])
                        vals[p[3]] = list(struct.unpack_from(e + PLY_T[p[2]] * c, body, off)); off += isz * c
                    else:
                        vals[p[2]] = struct.unpack_from(e + PLY_T[p[1]], body, off)[0]; off += struct.calcsize(PLY_T[p[1]])
                if name == "vertex":
                    verts.append((vals["x"], vals["y"], vals["z"]))
                elif name == "face":
                    faces.append(vals.get("vertex_indices") or vals.get("vertex_index") or [])
    tris = []
    for f in faces:
        for i in range(1, len(f) - 1):
            tris.append((f[0], f[i], f[i + 1]))
    return verts, tris


def read_obj(data):
    verts, tris = [], []
    for line in data.decode(errors="replace").splitlines():
        if line.startswith("v "):
            p = line.split(); verts.append((float(p[1]), float(p[2]), float(p[3])))
        elif line.startswith("f "):
            ix = [int(t.split("/")[0]) for t in line.split()[1:]]
            ix = [i - 1 if i > 0 else len(verts) + i for i in ix]
            for i in range(1, len(ix) - 1):
                tris.append((ix[0], ix[i], ix[i + 1]))
    return verts, tris


def _sub(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
def _cross(a, b): return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
def _dot(a, b): return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
def _norm(a):
    l = math.sqrt(_dot(a, a)) or 1.0
    return (a[0] / l, a[1] / l, a[2] / l)


def find_floor(verts, rng):
    """RANSAC: the biggest flat plane in the scan is the table or floor. Returns (normal, d, tolerance)."""
    import random
    sample = rng.sample(verts, min(4000, len(verts)))
    xs = [v[0] for v in sample]; ys = [v[1] for v in sample]; zs = [v[2] for v in sample]
    size = max(max(xs) - min(xs), max(ys) - min(ys), max(zs) - min(zs)) or 1.0
    tol = size * 0.012
    best, bn, bd = -1, None, 0.0
    for _ in range(300):
        a, b, c = rng.sample(sample, 3)
        n = _cross(_sub(b, a), _sub(c, a))
        if _dot(n, n) < 1e-18:
            continue
        n = _norm(n); d = -_dot(n, a)
        cnt = sum(1 for v in sample if abs(_dot(n, v) + d) < tol)
        if cnt > best:
            best, bn, bd = cnt, n, d
    if bn is None or best < len(sample) * 0.15:
        return None
    return bn, bd, tol


def clean_scan(verts, tris, height_mm=60.0, max_tris=150000, seed=1):
    """Stand the object on its base, cut away the table and background, scale it, and simplify it."""
    import random
    rng = random.Random(seed)
    if len(tris) < 20:
        raise PrinterError("The scan did not make a solid shape. Try again with more photos.")
    fl = find_floor(verts, rng)
    if fl:
        n, d, tol = fl
        # the object is on the side of the plane that holds most of what isn't the plane
        above = sum(1 for v in verts if _dot(n, v) + d > tol * 2); below = sum(1 for v in verts if _dot(n, v) + d < -tol * 2)
        if below > above:
            n, d = (-n[0], -n[1], -n[2]), -d
        h = [(_dot(n, v) + d) for v in verts]
        keep_v = [hh > tol * 1.5 for hh in h]
        tris = [t for t in tris if keep_v[t[0]] and keep_v[t[1]] and keep_v[t[2]]]
    else:
        n, h = (0.0, 0.0, 1.0), [v[2] for v in verts]
    # keep the largest connected piece (drops background walls, other objects and specks)
    parent = list(range(len(verts)))
    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]; i = parent[i]
        return i
    for a, b, c in tris:
        ra, rb, rc = root(a), root(b), root(c)
        if ra != rb: parent[ra] = rb
        rb = root(b)
        if rb != rc: parent[root(c)] = rb
    count = {}
    for t in tris:
        r = root(t[0]); count[r] = count.get(r, 0) + 1
    if not count:
        raise PrinterError("Nothing was left after removing the table. Keep the object in the middle of every photo.")
    big = max(count, key=count.get)
    tris = [t for t in tris if root(t[0]) == big]
    # rotate so the floor normal points up (+Z), floor at z=0
    up = _norm(n)
    ax = _norm(_cross(up, (1.0, 0.0, 0.0)) if abs(up[0]) < .9 else _cross(up, (0.0, 1.0, 0.0)))
    ay = _cross(up, ax)
    used = sorted({i for t in tris for i in t})
    pts = {i: (_dot(verts[i], ax), _dot(verts[i], ay), h[i] if fl else verts[i][2]) for i in used}
    zmin = min(p[2] for p in pts.values())          # sit on the bed even though the cut took a sliver off the bottom
    zs = [p[2] - zmin for p in pts.values()]
    tall = max(zs) or 1.0
    s = float(height_mm) / tall
    cx = (min(p[0] for p in pts.values()) + max(p[0] for p in pts.values())) / 2
    cy = (min(p[1] for p in pts.values()) + max(p[1] for p in pts.values())) / 2
    pts = {i: ((p[0] - cx) * s, (p[1] - cy) * s, (p[2] - zmin) * s) for i, p in pts.items()}
    # simplify by merging vertices on a grid until under max_tris
    cell = 0.0
    while len(tris) > max_tris:
        cell = cell * 1.5 if cell else height_mm / 400.0
        key = {i: (round(p[0] / cell), round(p[1] / cell), round(p[2] / cell)) for i, p in pts.items()}
        rep = {}
        for i, k in key.items():
            rep.setdefault(k, i)
        m = {i: rep[k] for i, k in key.items()}
        seen, nt = set(), []
        for a, b, c in tris:
            a, b, c = m[a], m[b], m[c]
            if a != b and b != c and a != c:
                k = tuple(sorted((a, b, c)))
                if k not in seen:
                    seen.add(k); nt.append((a, b, c))
        tris = nt
    out = bytearray(84); struct.pack_into("<I", out, 80, len(tris))
    for a, b, c in tris:
        out += struct.pack("<12fH", 0, 0, 0, *pts[a], *pts[b], *pts[c], 0)
    return bytes(out), len(tris)


# ---------------------------------------------------------------- make a model from photos: one photo with Meshy AI, or a scan on the scanner app
MESHY_API = os.environ.get("MESHY_API", "https://api.meshy.ai")
MAKE = {"jobs": []}
make_lock = threading.RLock()


def make_save():
    with make_lock:
        MAKE["jobs"] = MAKE["jobs"][-30:]
        save_json(cfg_path("scans/make.json"), MAKE)


def make_load():
    try:
        with open(cfg_path("scans/make.json")) as f:
            MAKE.update(json.load(f))
    except (OSError, ValueError):
        pass


def make_job(kind, uid, title, **kw):
    u = user(uid) if uid else None
    j = {"id": uuid.uuid4().hex[:10], "kind": kind, "user": uid or "", "uname": (u or {}).get("name") or "Someone",
         "title": (title or "My model").strip()[:60], "status": "working", "msg": "", "progress": 0, "created": time.time()}
    j.update(kw)
    with make_lock:
        MAKE["jobs"].append(j); make_save()
    return j


def make_set(j, **kw):
    with make_lock:
        j.update(kw); make_save()


def scanner_alive():
    try:
        return time.time() - os.path.getmtime(cfg_path("scans/.alive")) < 150
    except OSError:
        return False


def make_view(uid, token):
    admin = admin_of(token)
    ai_ok = bool(SET.get("meshy_key")) and (bool(admin) or bool(SET.get("ai_kids")))
    with make_lock:
        jobs = [{k: j.get(k) for k in ("id", "kind", "uname", "user", "title", "status", "msg", "progress", "created", "lib")}
                for j in MAKE["jobs"][-10:]][::-1]
    return {"ok": True, "ai": ai_ok, "ai_set": bool(SET.get("meshy_key")), "scanner": scanner_alive(), "jobs": jobs}


def meshy(method, path, body=None):
    req = urllib.request.Request(MESHY_API + path, json.dumps(body).encode() if body is not None else None, method=method,
                                 headers={"Authorization": "Bearer " + SET.get("meshy_key", ""), "Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            return r.status, json.loads(r.read() or b"{}")
    except urllib.error.HTTPError as e:
        try:
            j = json.loads(e.read() or b"{}")
        except ValueError:
            j = {}
        return e.code, j


def ai_run(j, image):
    try:
        uri = "data:image/jpeg;base64," + base64.b64encode(image).decode()
        body = {"image_url": uri, "should_texture": False, "target_formats": ["stl"], "moderation": True}
        code, r = meshy("POST", "/openapi/v2/image-to-3d", body)
        v2 = code < 300
        if not v2:
            code, r = meshy("POST", "/openapi/v1/image-to-3d", body)
        if code >= 300:
            msg = {401: "The Meshy key is not right. A grown-up can fix it in Settings.", 402: "The Meshy account is out of credits.",
                   429: "Meshy is busy. Try again in a minute."}.get(code) or (r.get("message") or f"Meshy refused it (HTTP {code}).")
            return make_set(j, status="failed", msg=msg)
        tid = r.get("id") or r.get("result")
        make_set(j, msg="Meshy is building the model", task=tid)
        end = time.time() + 20 * 60
        while time.time() < end:
            time.sleep(6)
            code, t = meshy("GET", f"/openapi/v2/tasks/{tid}" if v2 else f"/openapi/v1/image-to-3d/{tid}")
            if code >= 300:
                continue
            st = t.get("status")
            make_set(j, progress=int(t.get("progress") or 0))
            if st == "SUCCEEDED":
                urls = (t.get("output") or {}).get("model_urls") or t.get("model_urls") or {}
                if not urls.get("stl"):
                    return make_set(j, status="failed", msg="Meshy finished but sent no STL file.")
                with urllib.request.urlopen(urls["stl"], timeout=120) as r2:
                    stl = r2.read(200 * 1024 * 1024)
                res = lib_add(safe_name(j["title"]) + ".stl", stl, title=j["title"])
                return make_set(j, status="done", msg="Ready in My prints", progress=100, lib=res["id"])
            if st in ("FAILED", "CANCELED", "EXPIRED"):
                err = (t.get("task_error") or {}).get("message") if isinstance(t.get("task_error"), dict) else ""
                return make_set(j, status="failed", msg="Meshy could not make it" + (f": {err}" if err else ". Try a clearer photo of one object on a plain background."))
        make_set(j, status="failed", msg="Meshy took too long. Try again later.")
    except Exception as e:
        make_set(j, status="failed", msg=f"Something went wrong: {e}")


def scan_dir(jid):
    if not re.fullmatch(r"[0-9a-f]{10}", jid or ""):
        raise PrinterError("Unknown scan.")
    return cfg_path(f"scans/{jid}")


def scan_monitor():
    while True:
        time.sleep(10)
        with make_lock:
            todo = [j for j in MAKE["jobs"] if j["kind"] == "scan" and j["status"] in ("queued", "working")]
        for j in todo:
            try:
                d = scan_dir(j["id"])
                state = open(os.path.join(d, "state")).read().strip() if os.path.exists(os.path.join(d, "state")) else ""
                if state == "running":
                    step = ""
                    try:
                        with open(os.path.join(d, "log.txt"), "rb") as f:
                            f.seek(max(0, os.path.getsize(f.name) - 200000)); tail = f.read().decode(errors="replace")
                        steps = re.findall(r"::group::([^\n]+)", tail)
                        step = steps[-1].strip() if steps else ""
                    except OSError:
                        pass
                    mins = int((time.time() - os.path.getmtime(os.path.join(d, "state"))) // 60)
                    make_set(j, status="working", msg=(f"{step}, " if step else "Scanning, ") + f"{mins} min so far")
                elif state == "failed":
                    tail = ""
                    try:
                        tail = open(os.path.join(d, "log.txt"), errors="replace").read()[-4000:]
                    except OSError:
                        pass
                    hint = "Not enough photos matched up. Take 30 or more, moving a little each time, with the object in the middle." \
                        if re.search(r"(?i)no good initial image pair|not enough|0 images registered|failed to register", tail) else \
                        "The scanner could not build it. Try again with more, sharper photos."
                    make_set(j, status="failed", msg=hint)
                elif state == "done":
                    make_set(j, msg="Cleaning up the model")
                    cands = [l.strip() for l in open(os.path.join(d, "meshes.txt")).read().splitlines() if l.strip()] if os.path.exists(os.path.join(d, "meshes.txt")) else []
                    cands.sort(key=lambda p: (0 if "refine" in p.lower() else 1 if "mesh" in p.lower() else 2))
                    made = None
                    for c in cands:
                        try:
                            raw = open(c, "rb").read()
                            v, t = read_obj(raw) if c.lower().endswith(".obj") else read_ply(raw)
                            if len(t) < 50:
                                continue
                            stl, n = clean_scan(v, t, float(j.get("height") or 60))
                            made = lib_add(safe_name(j["title"]) + ".stl", stl, title=j["title"])
                            break
                        except PrinterError as e:
                            last = str(e)
                        except Exception as e:
                            last = f"{type(e).__name__}: {e}"
                    if made:
                        make_set(j, status="done", msg="Ready in My prints", lib=made["id"])
                        try:
                            for sub in ("images", "videos"):
                                shutil.rmtree(os.path.join(d, sub), ignore_errors=True)
                        except OSError:
                            pass
                    else:
                        make_set(j, status="failed", msg="The scan finished but no usable shape came out. Try again with more photos.")
                elif state == "" and not scanner_alive():
                    make_set(j, status="queued", msg="Waiting for the scanner app (it is not running)")
            except Exception as e:
                log(f"scan monitor: {e}")


# ---------------------------------------------------------------- web server
class Handler(BaseHTTPRequestHandler):
    server_version = "PocketSlicer/1"

    def _json(self, obj, code=200):
        b = json.dumps(obj).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(b)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(b)

    def _printer(self, given, kind="sdcp"):
        ip = (given or (self.server.printer if kind == "sdcp" else self.server.n4) or "").strip()
        if not private_ip(ip):
            raise PrinterError("Enter the printer's IP address (like 192.168.1.50) first.")
        return ip

    def do_GET(self):
        if self.path in ("/", "/index.html"):
            page = base64.b64decode(PAGE_B64).decode().replace(
                "<!--LAN-->", f'<link rel="manifest" href="/manifest.webmanifest"><meta name="theme-color" content="#00a86b"><link rel="icon" href="/icon-192.png">'
                f'<link rel="apple-touch-icon" href="/apple-touch-icon.png"><meta name="apple-mobile-web-app-capable" content="yes">'
                f'<meta name="mobile-web-app-capable" content="yes"><meta name="apple-mobile-web-app-title" content="Slicer">'
                f'<meta name="apple-mobile-web-app-status-bar-style" content="default">'
                f'<meta name="pocket-lan" content="1"><meta name="pocket-printer" content="{self.server.printer or ""}"><meta name="pocket-n4" content="{self.server.n4 or ""}">')
            b = page.encode()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(b)))
            self.end_headers()
            self.wfile.write(b)
        elif self.path in ICONS or self.path in ("/manifest.webmanifest", "/sw.js"):
            if self.path in ICONS:
                b, ct = base64.b64decode(ICONS[self.path]), "image/png"
            elif self.path == "/sw.js":
                b, ct = SW.encode(), "text/javascript"
            else:
                b, ct = MANIFEST.encode(), "application/manifest+json"
            self.send_response(200)
            self.send_header("Content-Type", ct)
            self.send_header("Content-Length", str(len(b)))
            self.send_header("Cache-Control", "no-cache")
            self.end_headers()
            self.wfile.write(b)
        elif self.path.startswith("/api/file/"):
            item = kept.get(self.path[10:])
            if not item:
                return self.send_error(404, "That file has expired. Save it again.")
            _, name, data = item
            self.send_response(200)
            self.send_header("Content-Type", "application/octet-stream")
            self.send_header("Content-Disposition", f'attachment; filename="{name}"')
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
        elif self.path in ("/ca.mobileconfig", "/ca.crt"):
            c = self.server.certs
            if not c:
                return self.send_error(404, "HTTPS is not set up on this server.")
            if self.path == "/ca.crt":
                b, ct, fn = open(c["ca"], "rb").read(), "application/x-x509-ca-cert", "pocket-slicer-ca.crt"
            else:
                b, ct, fn = ca_profile(c["ca"]), "application/x-apple-aspen-config", "Pocket-Slicer.mobileconfig"
            self.send_response(200)
            self.send_header("Content-Type", ct)
            self.send_header("Content-Disposition", f'attachment; filename="{fn}"')
            self.send_header("Content-Length", str(len(b)))
            self.end_headers()
            self.wfile.write(b)
        elif self.path.startswith("/api/search?"):
            q = urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query)
            u = user(self.headers.get("X-User") or "")
            if u and not u.get("find", True):
                return self._json({"ok": False, "message": "Search is turned off for you. Ask a grown-up."})
            try:
                easy = (q.get("easy") or ["0"])[0] == "1" or bool(u and u.get("easy") == "always")
                self._json(search_printables((q.get("q") or [""])[0].strip(), int((q.get("offset") or ["0"])[0] or 0), easy))
            except (PrinterError, ValueError) as e:
                self._json({"ok": False, "message": str(e)})
        elif self.path.startswith("/api/model?"):
            q = urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query)
            try:
                self._json(printables_model(re.sub(r"\D", "", (q.get("id") or [""])[0])))
            except PrinterError as e:
                self._json({"ok": False, "message": str(e)})
        elif self.path == "/api/settings":
            self._json(settings_view(admin_of(self.headers.get("X-Token"))))
        elif self.path == "/api/make":
            self._json(make_view(self.headers.get("X-User"), self.headers.get("X-Token")))
        elif self.path == "/api/queue":
            self._json(q_view())
        elif self.path == "/api/library":
            self._json({"ok": True, "items": lib_list()})
        elif self.path.startswith("/library/"):
            parts = [urllib.parse.unquote(x) for x in self.path.split("?")[0].split("/")[2:]]
            try:
                if len(parts) != 2:
                    raise PrinterError("Not found")
                mid, n = parts
                p = os.path.join(mdir(mid), n) if n in ("thumb.jpg", "thumb.png") else lib_file(mid, n)
                b = open(p, "rb").read()
            except (PrinterError, OSError):
                return self.send_error(404)
            self.send_response(200)
            self.send_header("Content-Type", {"jpg": "image/jpeg", "png": "image/png"}.get(n[-3:].lower(), "application/octet-stream"))
            self.send_header("Content-Length", str(len(b)))
            self.send_header("Cache-Control", "max-age=300")
            self.end_headers()
            self.wfile.write(b)
        elif self.path == "/api/version":
            self._json({"ok": True, "build": BUILD, "https": bool(self.server.certs)})
        elif self.path.startswith("/api/status"):
            m = re.search(r"printer=([0-9.]+)", self.path)
            kind = "moonraker" if "kind=moonraker" in self.path else "sdcp"
            try:
                ip = self._printer(m and m.group(1), kind)
                self._json({"ok": True, **mr_summary(mr_state(ip))} if kind == "moonraker" else do_status(ip))
            except PrinterError as e:
                self._json({"ok": False, "message": str(e)})
        else:
            self.send_error(404)

    def do_POST(self):
        if self.path == "/api/update":
            try:
                new = fetch_update(self.server.update_url)
            except Exception as e:
                return self._json({"ok": False, "updated": False, "message": f"Could not check GitHub: {e}"})
            if not new:
                return self._json({"ok": True, "updated": False, "message": f"You have the latest version ({BUILD})."})
            if print_lock.locked():
                return self._json({"ok": False, "updated": False, "message": "A job is being sent to a printer. Try again when it finishes."})
            self._json({"ok": True, "updated": True, "build": build_of(new)})
            threading.Timer(0.5, install_update, args=(new, False)).start()
            return
        if self.path == "/api/keep":
            n = int(self.headers.get("Content-Length") or 0)
            if not 0 < n < 300 * 1024 * 1024:
                return self._json({"ok": False, "message": "Nothing to save."})
            name = re.sub(r"[^A-Za-z0-9_.-]+", "_", self.headers.get("X-Name") or "pocket.gcode")[:90]
            now = time.time()
            for k in [k for k, v in kept.items() if now - v[0] > 1800]:
                del kept[k]
            while len(kept) >= 6:
                del kept[min(kept, key=lambda k: kept[k][0])]
            fid = uuid.uuid4().hex
            kept[fid] = (now, name, self.rfile.read(n))
            return self._json({"ok": True, "id": fid})
        if self.path.startswith("/api/library/"):
            return self._library_post()
        if self.path.startswith(("/api/settings", "/api/login", "/api/setup", "/api/logout", "/api/queue/")):
            return self._admin_post()
        if self.path.startswith("/api/make/"):
            return self._make_post()
        if self.path != "/api/print":
            return self.send_error(404)
        try:
            kind = "moonraker" if self.headers.get("X-Kind") == "moonraker" else "sdcp"
            ip = self._printer(self.headers.get("X-Printer"), kind)
            n = int(self.headers.get("Content-Length") or 0)
            if not 0 < n < 300 * 1024 * 1024:
                raise PrinterError("No G-code received.")
            data = self.rfile.read(n)
            name = re.sub(r"[^A-Za-z0-9_.-]+", "_", self.headers.get("X-Name") or "pocket.gcode")[:80]
            if not name.lower().endswith(".gcode"):
                name += ".gcode"
            start = self.headers.get("X-Start") == "1"
            pr = "n4max" if kind == "moonraker" else "cc"
            if start and printer_ip(pr):
                tmp = cfg_path(f"queue/{uuid.uuid4().hex[:10]}.gcode")
                os.makedirs(os.path.dirname(tmp), exist_ok=True)
                open(tmp, "wb").write(data)
                j = q_add(self.headers.get("X-User") or "", pr, os.path.splitext(name)[0], "tmp", tmp, name)
                ahead = len([x for x in Q["jobs"] if x["printer"] == pr and x["status"] in ACTIVE and x is not j])
                return self._json({"ok": True, "message": "Added to the print queue." + (f" {ahead} ahead of it." if ahead else " It starts as soon as the printer is free.")})
            if kind == "moonraker":
                if not print_lock.acquire(blocking=False):
                    raise PrinterError("Another job is being sent right now. Wait a moment.")
                try:
                    self._json(mr_print(ip, name, data, start))
                finally:
                    print_lock.release()
            else:
                self._json(do_print(ip, name, data, start))
        except PrinterError as e:
            self._json({"ok": False, "message": str(e)})

    def _body(self, limit=400 * 1024 * 1024):
        n = int(self.headers.get("Content-Length") or 0)
        if not 0 < n < limit:
            raise PrinterError("Nothing was sent.")
        return self.rfile.read(n)

    def _library_post(self):
        h = lambda k: urllib.parse.unquote(self.headers.get(k) or "")
        try:
            what = self.path.split("?")[0][len("/api/library/"):]
            if what == "add":
                return self._json(lib_add(h("X-Name"), self._body(), h("X-Printables"), h("X-Title"), h("X-Image")))
            if what == "addfile":
                return self._json(lib_add_file(h("X-Id"), h("X-Name"), self._body()))
            if what == "thumb":
                mid = h("X-Id")
                img = self._body(4 * 1024 * 1024)
                if not img.startswith(b"\x89PNG") or not read_meta(mid):
                    raise PrinterError("Bad picture.")
                open(os.path.join(mdir(mid), "thumb.png"), "wb").write(img)
                return self._json({"ok": True})
            if what == "gcode":
                info = json.loads(h("X-Info") or "{}")
                return self._json(lib_save_gcode(h("X-Id"), h("X-File"), h("X-Printer"), self._body(), info))
            if what == "delete":
                if not admin_of(self.headers.get("X-Token")):
                    raise PrinterError("Only a grown-up can delete.")
                return self._json(lib_delete(h("X-Id")))
            return self.send_error(404)
        except (PrinterError, ValueError, zipfile.BadZipFile, ET.ParseError, KeyError) as e:
            msg = str(e) if isinstance(e, PrinterError) else f"That file could not be read ({type(e).__name__})."
            return self._json({"ok": False, "message": msg})

    def _admin_post(self):
        try:
            body = json.loads(self._body(1024 * 1024) or b"{}") if int(self.headers.get("Content-Length") or 0) else {}
            path, admin = self.path.split("?")[0], admin_of(self.headers.get("X-Token"))
            if path == "/api/setup":
                return self._json(setup_admin(body.get("name", ""), body.get("pin", "")))
            if path == "/api/login":
                return self._json(login(body.get("user", ""), body.get("pin", "")))
            if path == "/api/logout":
                with set_lock:
                    SET.get("tokens", {}).pop(self.headers.get("X-Token") or "", None); save_settings()
                return self._json({"ok": True})
            if path == "/api/settings":
                if not admin:
                    raise PrinterError("Sign in as a grown-up first.")
                return self._json(settings_update(admin, body))
            if path == "/api/queue/cancel":
                with q_lock:
                    j = next((j for j in Q["jobs"] if j["id"] == body.get("id")), None)
                    if not j or j["status"] != "queued":
                        raise PrinterError("Only prints that are still waiting can be cancelled here. Stop a running print on the printer.")
                    j.update(status="cancelled", msg="Cancelled", ended=time.time()); q_save()
                return self._json(q_view())
            if path == "/api/queue/move":
                if not admin:
                    raise PrinterError("Only a grown-up can change the order.")
                with q_lock:
                    j = next((j for j in Q["jobs"] if j["id"] == body.get("id") and j["status"] == "queued"), None)
                    if not j:
                        raise PrinterError("That print is not waiting any more.")
                    line = sorted([x for x in Q["jobs"] if x["status"] == "queued" and x["printer"] == j["printer"]], key=q_order)
                    i = line.index(j); k = i - 1 if body.get("dir") == "up" else i + 1
                    if 0 <= k < len(line):
                        o = line[k]
                        j["priority"], o["priority"] = o["priority"], j["priority"]
                        j["created"], o["created"] = o["created"], j["created"]
                    q_save()
                return self._json(q_view())
            if path == "/api/queue/clear":
                with q_lock:
                    pstate(body.get("printer", "cc")).update(needs_clear=False, last=""); q_save()
                q_wake.set()
                return self._json(q_view())
            if path == "/api/queue/add":
                pr = body.get("printer", "cc")
                if body.get("lib"):
                    mid, n = body["lib"]
                    if not os.path.exists(lib_gcode_path(mid, n, pr)):
                        raise PrinterError("Slice it first.")
                    title = (read_meta(mid) or {}).get("name") or n
                    if len((read_meta(mid) or {}).get("files", {})) > 1:
                        title += " (" + os.path.splitext(n)[0] + ")"
                    gname = re.sub(r"[^A-Za-z0-9_.-]+", "_", os.path.splitext(n)[0])[:50] + time.strftime("_%m%d-%H%M") + ".gcode"
                    j = q_add(self.headers.get("X-User") or "", pr, title, "lib", [mid, n], gname)
                else:
                    raise PrinterError("Nothing to print.")
                v = q_view(); v["job"] = j["id"]
                return self._json(v)
            return self.send_error(404)
        except (PrinterError, ValueError) as e:
            return self._json({"ok": False, "message": str(e)})

    def _make_post(self):
        h = lambda k: urllib.parse.unquote(self.headers.get(k) or "")
        try:
            path = self.path.split("?")[0]
            q = urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query)
            uid, admin = h("X-User"), admin_of(self.headers.get("X-Token"))
            if path == "/api/make/ai":
                if not SET.get("meshy_key"):
                    raise PrinterError("One-photo models need a Meshy key. A grown-up can add it in Settings.")
                if not admin and not SET.get("ai_kids"):
                    raise PrinterError("Ask a grown-up to make this one.")
                img = self._body(20 * 1024 * 1024)
                if img[:3] != b"\xff\xd8\xff" and img[:8] != b"\x89PNG\r\n\x1a\n":
                    raise PrinterError("Send a JPG or PNG photo.")
                j = make_job("ai", uid, h("X-Title"), msg="Sending the photo to Meshy")
                threading.Thread(target=ai_run, args=(j, img), daemon=True).start()
                return self._json({"ok": True, "id": j["id"]})
            if path == "/api/make/scan":
                body = json.loads(self._body(65536) or b"{}")
                try:
                    height = min(300.0, max(5.0, float(body.get("height") or 60)))
                except ValueError:
                    height = 60.0
                j = make_job("scan", uid, body.get("title"), status="uploading", msg="Uploading photos", height=height)
                os.makedirs(os.path.join(scan_dir(j["id"]), "images"), exist_ok=True)
                return self._json({"ok": True, "id": j["id"]})
            if path == "/api/make/scan/file":
                jid = (q.get("id") or [""])[0]
                d = scan_dir(jid)
                if not os.path.isdir(d):
                    raise PrinterError("Unknown scan.")
                name = safe_name((q.get("name") or ["photo.jpg"])[0])
                ext = os.path.splitext(name)[1].lower()
                sub = "videos" if ext in (".mp4", ".mov", ".m4v", ".webm", ".mkv") else "images" if ext in (".jpg", ".jpeg", ".png") else None
                if not sub:
                    raise PrinterError("Photos (JPG, PNG) and videos (MP4, MOV) only.")
                data = self._body(1024 * 1024 * 1024)
                os.makedirs(os.path.join(d, sub), exist_ok=True)
                with open(os.path.join(d, sub, name), "wb") as f:
                    f.write(data)
                return self._json({"ok": True})
            if path == "/api/make/scan/go":
                body = json.loads(self._body(65536) or b"{}")
                d = scan_dir(body.get("id", ""))
                n = sum(len(os.listdir(os.path.join(d, s))) for s in ("images", "videos") if os.path.isdir(os.path.join(d, s)))
                with make_lock:
                    j = next((x for x in MAKE["jobs"] if x["id"] == body.get("id")), None)
                if not j or not n:
                    raise PrinterError("No photos arrived. Try again.")
                open(os.path.join(d, "queued"), "w").write("1")
                make_set(j, status="queued", msg="Waiting for the scanner" if scanner_alive() else "Waiting for the scanner app (it is not running)")
                return self._json({"ok": True})
            return self.send_error(404)
        except (PrinterError, ValueError) as e:
            return self._json({"ok": False, "message": str(e)})

    def log_message(self, fmt, *a):
        if "/api/" in (a[0] if a else ""):
            log(self.address_string(), fmt % a)


def main():
    ap = argparse.ArgumentParser(description="Pocket Slicer LAN server")
    ap.add_argument("--port", type=int, default=int(os.environ.get("PORT", 8765)))
    ap.add_argument("--printer", default=os.environ.get("PRINTER_IP", ""), help="Centauri Carbon IP, e.g. 192.168.1.50")
    ap.add_argument("--neptune4", default=os.environ.get("NEPTUNE4_IP", ""), help="Neptune 4 Max IP (optional)")
    ap.add_argument("--update-minutes", type=float, default=float(os.environ.get("UPDATE_MINUTES", 15)),
                    help="check GitHub for a new version this often; 0 turns it off")
    ap.add_argument("--update-url", default=os.environ.get("UPDATE_URL", UPDATE_URL))
    ap.add_argument("--config", default=os.environ.get("CONFIG_DIR", "/app"), help="folder for settings.json and the print queue (writable)")
    ap.add_argument("--library", default=os.environ.get("LIBRARY_DIR", "/app/library"), help="folder for the kids' library (writable)")
    ap.add_argument("--host-ip", default=os.environ.get("HOST_IP", ""), help="this server's address, e.g. 192.168.1.27 (turns on HTTPS)")
    ap.add_argument("--data-dir", default=os.environ.get("DATA_DIR", "/app/certs"), help="where HTTPS certificates are kept (must be writable)")
    a = ap.parse_args()
    LIB["dir"] = a.library
    CFG["dir"] = a.config
    CFG["args"] = {"cc": a.printer, "n4max": a.neptune4}
    load_settings()
    q_load()
    make_load()
    threading.Thread(target=scan_monitor, daemon=True).start()
    threading.Thread(target=q_worker, daemon=True).start()
    srv = DualServer(("0.0.0.0", a.port), Handler)
    srv.certs = ensure_certs(a.data_dir, a.host_ip)
    if srv.certs:
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        ctx.load_cert_chain(srv.certs["crt"], srv.certs["key"])
        srv.ssl_ctx = ctx
        log(f"HTTPS on too: https://{a.host_ip}:{a.port}  (iPhone/iPad setup: /ca.mobileconfig)")
    srv.printer, srv.n4, srv.update_url = a.printer, a.neptune4, a.update_url
    if a.update_minutes > 0:
        threading.Thread(target=updater, args=(a.update_url, a.update_minutes), daemon=True).start()
    log(f"Pocket Slicer {BUILD} on http://0.0.0.0:{a.port}  carbon={a.printer or '-'}  neptune4={a.neptune4 or '-'}  updates every {a.update_minutes:g} min" if a.update_minutes > 0 else f"Pocket Slicer {BUILD} on http://0.0.0.0:{a.port}  (auto-update off)")
    srv.serve_forever()


if __name__ == "__main__":
    main()
