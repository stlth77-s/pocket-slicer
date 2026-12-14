#!/usr/bin/env python3
"""Pocket Slicer LAN server.

Serves the Pocket Slicer page to phones on your network and sends sliced
G-code straight to an Elegoo Centauri Carbon (SDCP, firmware 1.x) on the
same network: upload over HTTP to port 3030, then start over its WebSocket.
Also sends to a Neptune 4 series printer through its Moonraker API.

Standard library only. Run:  python3 pocket_slicer.py --port 8765 --printer 192.168.1.50
"""
import argparse, base64, io, xml.etree.ElementTree as ET, zipfile, urllib.parse, urllib.request, hashlib, http.client, ipaddress, json, os, plistlib, re, shutil, socket, ssl, struct, subprocess, sys, threading, time, uuid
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
            ack = p.request(128, {"Filename": name, "StartLayer": 0, "Calibration_switch": 1, "PrintPlatformType": 0,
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
NOT_FOR_KIDS = re.compile(r"\b(nsfw|sexy|nude|naked|boob|penis|gun|guns|pistol|rifle|ar-?15|glock|ammo|ammunition|silencer|suppressor|"
                          r"weapon|knife|knives|blade|dagger|switchblade|brass knuckle|drug|weed|bong|pipe|vape|skull mask)\b", re.I)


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
    return not m.get("nsfw") and not m.get("premium") and not (m.get("price") or 0) and not NOT_FOR_KIDS.search(m.get("name") or "")


def search_printables(q, offset=0):
    d = printables("""query S($query: String!, $limit: Int, $offset: Int) {
      result: searchPrints2(query: $query, printType: print, limit: $limit, offset: $offset, ordering: best_match) {
        totalCount items { id name slug likesCount downloadCount premium price nsfw user { publicUsername } image { filePath } } } }""",
                   {"query": q[:80], "limit": 36, "offset": offset})
    res = d.get("result") or {}
    items = [{"id": str(m["id"]), "name": m.get("name") or "", "author": (m.get("user") or {}).get("publicUsername") or "",
              "likes": m.get("likesCount") or 0, "downloads": m.get("downloadCount") or 0,
              "image": MEDIA + m["image"]["filePath"] if (m.get("image") or {}).get("filePath") else "",
              "url": f"https://www.printables.com/model/{m['id']}-{m.get('slug') or ''}"}
             for m in res.get("items") or [] if kid_ok(m)]
    return {"ok": True, "items": items, "total": res.get("totalCount") or 0, "next": offset + 36}


def printables_model(mid):
    d = printables("""query M($id: ID!) { model: print(id: $id) {
        id name slug summary nsfw premium price user { publicUsername } license { name abbreviation }
        image { filePath } images { filePath } stls { id name fileSize } } }""", {"id": mid})
    m = d.get("model")
    if not m or not kid_ok(m):
        raise PrinterError("That model is not available here.")
    return {"ok": True, "id": str(m["id"]), "name": m.get("name") or "", "summary": m.get("summary") or "",
            "author": (m.get("user") or {}).get("publicUsername") or "",
            "license": ((m.get("license") or {}).get("name") or ""),
            "images": [MEDIA + i["filePath"] for i in ([m.get("image")] + (m.get("images") or [])[:5]) if i and i.get("filePath")],
            "files": [{"name": f.get("name"), "size": f.get("fileSize")} for f in m.get("stls") or []],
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
        for info in z.infolist():
            n = info.filename
            if info.is_dir() or "__MACOSX" in n or not n.lower().endswith((".stl", ".3mf")):
                continue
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
                meta.update(name=info["name"], url=info["url"], author=info["author"], license=info["license"])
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
                        "image": meta.get("image", ""),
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
            try:
                self._json(search_printables((q.get("q") or [""])[0].strip(), int((q.get("offset") or ["0"])[0] or 0)))
            except (PrinterError, ValueError) as e:
                self._json({"ok": False, "message": str(e)})
        elif self.path.startswith("/api/model?"):
            q = urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query)
            try:
                self._json(printables_model(re.sub(r"\D", "", (q.get("id") or [""])[0])))
            except PrinterError as e:
                self._json({"ok": False, "message": str(e)})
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
            if what == "print":
                mid, n = h("X-Id"), h("X-File")
                g = lib_file(mid, n) + ".cc.gcode"
                g = os.path.join(os.path.dirname(g), "gcode", os.path.basename(g))
                if not os.path.exists(g):
                    raise PrinterError("Slice it first.")
                ip = self._printer(h("X-Printer-Ip"), "sdcp")
                stamp = time.strftime("%m%d-%H%M")
                job = re.sub(r"[^A-Za-z0-9_.-]+", "_", os.path.splitext(n)[0])[:50] + f"_{stamp}.gcode"
                return self._json(do_print(ip, job, open(g, "rb").read(), True))
            return self.send_error(404)
        except (PrinterError, ValueError, zipfile.BadZipFile, ET.ParseError, KeyError) as e:
            msg = str(e) if isinstance(e, PrinterError) else f"That file could not be read ({type(e).__name__})."
            return self._json({"ok": False, "message": msg})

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
    ap.add_argument("--library", default=os.environ.get("LIBRARY_DIR", "/app/library"), help="folder for the kids' library (writable)")
    ap.add_argument("--host-ip", default=os.environ.get("HOST_IP", ""), help="this server's address, e.g. 192.168.1.27 (turns on HTTPS)")
    ap.add_argument("--data-dir", default=os.environ.get("DATA_DIR", "/app/certs"), help="where HTTPS certificates are kept (must be writable)")
    a = ap.parse_args()
    LIB["dir"] = a.library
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
