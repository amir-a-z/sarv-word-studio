# -*- coding: utf-8 -*-
import json
import os
import sys
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import quote, unquote

HERE = Path(__file__).resolve().parent
PORT = int(os.environ.get("MCW_PORT", "8765"))
PREVIEW_OUT = HERE / "preview_out"

SHIM = """
<script>
window.__MCW_PREVIEW = true;
function _j(url, body){
  return fetch(url, body !== undefined ? {method:'POST', headers:{'Content-Type':'application/json'}, body: JSON.stringify(body)} : {})
    .then(function(r){
      if (!r.ok) throw new Error('HTTP ' + r.status);
      return r.json();
    });
}
window.pywebview = { api: {
  get_capabilities: function(){ return _j('/api/capabilities', {}); },
  check_fonts: function(n){ return _j('/api/check_fonts', {names: n}); },
  get_default_folder: function(){ return _j('/api/default_folder').then(function(r){ return r.path; }); },
  render_preview: function(c, f, force){ return _j('/api/preview', {content: c, font_fa: f, force: force}); },
  render_circuit_preview: function(c, line){ return _j('/api/circuit-preview', {content: c, line: line}); },
  validate_document: function(c){ return _j('/api/validate', {content: c}); },
  check_target: function(f, n){ return _j('/api/check_target', {folder: f, filename: n}); },
  start_generation: function(p){ return _j('/api/start_generation', p); },
  poll_generation: function(id){ return _j('/api/poll/' + id); },
  select_output_folder: function(){ return Promise.resolve({success:false, error:'انتخاب پوشه فقط در نسخهٔ دسکتاپ (PyWebView) ممکن است؛ خروجی در پوشهٔ preview_out ذخیره می‌شود.'}); },
  open_file: function(p){
    var b = String(p).split(/[\\\\/]/).pop();
    var link = document.createElement('a');
    link.href = '/download/' + encodeURIComponent(b);
    link.download = b;
    document.body.appendChild(link);
    link.click();
    link.remove();
    return Promise.resolve({success:true});
  },
  set_dirty: function(v){ return Promise.resolve(true); }
}};
setTimeout(function(){ window.dispatchEvent(new Event('pywebviewready')); }, 60);
</script>
"""


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "MCWPreview/2.0"

    def log_message(self, fmt, *args):
        sys.stderr.write("[preview] " + (fmt % args) + "\n")

    def _send(self, code: int, body: bytes, ctype: str, extra=None):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        if extra:
            for k, v in extra.items():
                self.send_header(k, v)
        self.end_headers()
        try:
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def _json(self, obj, code=200):
        self._send(code, json.dumps(obj, ensure_ascii=False, default=str).encode("utf-8"),
                   "application/json; charset=utf-8")

    def _read_json(self):
        try:
            n = int(self.headers.get("Content-Length") or 0)
            raw = self.rfile.read(n) if n else b"{}"
            data = json.loads(raw.decode("utf-8") or "{}")
            return data if isinstance(data, dict) else {}
        except Exception:
            return {}

    def do_GET(self):
        path = unquote(self.path.split("?")[0])
        if path in ("/", "/index.html"):
            self._send(200, self.server.page, "text/html; charset=utf-8")
            return
        if path == "/api/capabilities":
            self._json(self.server.api.get_capabilities())
            return
        if path.startswith("/download/"):
            name = os.path.basename(path[len("/download/"):])
            fp = self.server.output_folder / name
            if fp.suffix.lower() == ".docx" and fp.is_file() and not fp.is_symlink():
                data = fp.read_bytes()
                self._send(200, data,
                           "application/vnd.openxmlformats-officedocument.wordprocessingml.document",
                           {"Content-Disposition": f"attachment; filename*=UTF-8''{quote(name, safe='')}"})
            else:
                self._json({"error": "file not found"}, 404)
            return
        if path.startswith("/api/poll/"):
            tid = path[len("/api/poll/"):]
            self._json(self.server.api.poll_generation(tid))
            return
        if path == "/api/default_folder":
            self._json({"path": str(self.server.output_folder)})
            return
        self._json({"error": "not found"}, 404)

    def do_POST(self):
        path = self.path.split("?")[0]
        body = self._read_json()
        api = self.server.api
        if path == "/api/capabilities":
            self._json(api.get_capabilities())
            return
        if path == "/api/check_fonts":
            self._json(api.check_fonts(body.get("names") or []))
            return
        if path == "/api/preview":
            self._json(api.render_preview(body.get("content", ""), body.get("font_fa"), body.get("force") is True))
            return
        if path == "/api/circuit-preview":
            self._json(api.render_circuit_preview(body.get("content", ""), body.get("line")))
            return
        if path == "/api/validate":
            self._json(api.validate_document(body.get("content", "")))
            return
        if path == "/api/check_target":
            self._json(api.check_target(str(self.server.output_folder), body.get("filename", "")))
            return
        if path == "/api/start_generation":
            params = dict(body)
            params["folder"] = str(self.server.output_folder)
            params.setdefault("overwrite", False)
            self._json(api.start_generation(params))
            return
        if path == "/api/open_file":
            p = body.get("filepath", "")
            name = os.path.basename(str(p))
            self._json({"success": True, "download": "/download/" + name})
            return
        self._json({"error": "not found"}, 404)


def main(*, api=None, html=None, host="0.0.0.0"):
    if api is None or html is None:
        from app import ApiCore, HTML_UI

        if api is None:
            api = ApiCore()
        if html is None:
            html = HTML_UI

    PREVIEW_OUT.mkdir(exist_ok=True)
    with ThreadingHTTPServer((host, PORT), Handler) as server:
        server.api = api
        server.page = html.replace("</body>", SHIM + "\n</body>").encode("utf-8")
        server.output_folder = PREVIEW_OUT
        print(f"Sarv Word Studio — http://127.0.0.1:{server.server_port}", flush=True)
        print(f"output folder: {server.output_folder}", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    main()
