#!/usr/bin/env python3
"""Rebuild pocket_slicer.py (server with page inside) and web/index.html from src/."""
import base64, pathlib
root = pathlib.Path(__file__).parent
src = root / "src"
page = (src / "page.html").read_text()
page = page.replace("<script>/*CLIPPER*/</script>", "<script>" + (src / "vendor/clipper.js").read_text() + "</script>")
page = page.replace("<script>/*CORE*/</script>", "<script>" + (src / "core.js").read_text() + "</script>")
page = page.replace("<script>/*EARCUT*/</script>", "<script>" + (src / "vendor/earcut.js").read_text() + "</script>")
page = page.replace("<script>/*FIDGET*/</script>", "<script>" + (src / "fidget.js").read_text() + "</script>")
(root / "web").mkdir(exist_ok=True)
(root / "web/index.html").write_text(page)
import datetime
build = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
server = (src / "server_src.py").read_text().replace('"__PAGE__"', '"' + base64.b64encode(page.encode()).decode() + '"').replace('"__BUILD__"', '"' + build + '"')
for n in ("180", "192", "512"):
    server = server.replace(f'"__ICON{n}__"', '"' + base64.b64encode((src / f"icons/icon-{n}.png").read_bytes()).decode() + '"')
(root / "pocket_slicer.py").write_text(server)
print("built", len(page), "byte page,", len(server), "byte server")
