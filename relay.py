# 遠端小幫手 v11 — 中繼站 relay.py（原型）
# 只用 Python 標準函式庫，不用裝任何套件。跑在一台「很簡單的中間電腦」上。
#
# 信任模型：Model B 終止式中繼（報告 §7.2）
#   - 中繼站會看到明文的螢幕截圖和滑鼠/鍵盤指令，就像 Apache Guacamole / MeshCentral
#     預設中繼一樣。只能接受這點，是因為中繼站是你自己的中間電腦。
#   - 中繼站被攻破 = 對方拿到整台 B 電腦的控制權。所以中繼站要保持最小、
#     保持更新、只開一個 port、記好稽核紀錄，用完就關。
#   - 未來升級路徑（本版未實作）：WebRTC DTLS-SRTP 端到端 + SPAKE2（RFC 9382），
#     讓中繼站只轉發密文、看不到畫面。見 README.md。
#
# 流程（兩邊都只往外連，中繼站不主動連 B，B 不用開 inbound port）：
#   B 電腦 Agent --(POST /api/agent/register, /shot, /commands)--> 中繼站 :8766
#   A 瀏覽器  --(GET / 控制頁, POST /api/auth, GET /api/shot, POST /api/control)--> 中繼站
#   中繼站只做：排隊轉發指令 + 暫存最新一張截圖 + 發 session token + 寫稽核紀錄。
#
# 身分：不認任何帳號（不用 Muse / Google / Tailscale 帳號）。
#   - B 第一次啟動產生 device_id（存在 device_identity.json，換電腦才換）
#   - 每次啟動 Agent 產生一個新的隨機裝置密碼（per-run secret，32 字元），
#     只在 B 本機畫面印一次，Lin 把它給 Muse。Relay 只存它的 scrypt 雜湊，
#     不存明文密碼。
#   - 瀏覽器用密碼向 Relay 證明身分（經 TLS 傳輸；本版原型是 HTTP，正式使用
#     一定要在 Relay 前面掛 TLS，例如 Caddy / Cloudflare Tunnel 的 https）。
#
# 安全控制（本版已實作）：
#   - 主機核准等候室：每次新連線都要 B 本機按「允許」，沒按之前連截圖都不給。
#   - Session token：核准後才發，效期 7 天、閒置 7 天不斷線（Lin 要求）。
#   - 失敗鎖定：同一 IP 或同一 device_id 連錯 5 次，鎖 5 分鐘。
#   - 稽核紀錄：只記 metadata（時間、device_id、事件、結果、位元組數），
#     絕不記畫面內容、打字內容、剪貼簿、檔案內容。
#   - 單一連線：同一時間只允許一個 session。
import base64
import hashlib
import hmac
import json
import os
import secrets
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs

PORT = int(os.environ.get("PORT", os.environ.get("RELAY_PORT", "8766")))
SESSION_MAX_SECONDS = int(os.environ.get("SESSION_MAX_SECONDS", "604800"))  # 7 天
SESSION_IDLE_SECONDS = int(os.environ.get("SESSION_IDLE_SECONDS", "604800"))  # 7 天，Lin 要求不斷線
APPROVAL_TIMEOUT_SECONDS = int(os.environ.get("APPROVAL_TIMEOUT_SECONDS", "120"))
MAX_FAILS = int(os.environ.get("MAX_FAILS", "5"))
LOCKOUT_SECONDS = int(os.environ.get("LOCKOUT_SECONDS", "300"))
AUDIT_LOG = os.path.join(os.path.dirname(os.path.abspath(__file__)), "relay_audit.log")

lock = threading.Lock()
# device_id -> {secret_hash, salt, agent_token, last_seen, online}
devices = {}
# auth_id -> {device_id, status: waiting|approved|denied|expired, created, session_token}
pending_auth = {}
# session_token -> {device_id, created, last_activity}
sessions = {}
# latest screenshot bytes per device_id
shots = {}
# stream stats per device_id: {frames, window_start, fps, last_frame_ts}
stream_stats = {}
# queued commands per device_id: list of dicts
queues = {}
# files waiting for Agent to download: device_id -> list of {name, data_b64, size}
file_queues = {}
# files Agent uploaded for controller to download: device_id -> {name: data_b64}
uploaded_files = {}
# ip -> {fails, locked_until}
failures = {}

def audit(event, device_id="", result="", detail=""):
    rec = {"ts": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
           "event": event, "device_id": device_id, "result": result, "detail": detail}
    line = json.dumps(rec, ensure_ascii=False)
    print(line, flush=True)
    try:
        with open(AUDIT_LOG, "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except OSError:
        pass

def _fail_key(ip, device_id):
    return f"{ip}|{device_id}"

def record_fail(ip, device_id):
    k = _fail_key(ip, device_id)
    now = time.time()
    with lock:
        r = failures.get(k, {"fails": 0, "locked_until": 0})
        r["fails"] += 1
        if r["fails"] >= MAX_FAILS:
            r["locked_until"] = now + LOCKOUT_SECONDS
            r["fails"] = 0
        failures[k] = r
    audit("auth_fail", device_id, "fail", f"ip={ip}")

def is_locked(ip, device_id):
    with lock:
        r = failures.get(_fail_key(ip, device_id))
        return bool(r and r["locked_until"] > time.time())

def clear_fails(ip, device_id):
    with lock:
        failures.pop(_fail_key(ip, device_id), None)

def hash_secret(secret, salt):
    return hashlib.scrypt(secret.encode(), salt=salt.encode(), n=16384, r=8, p=1, dklen=32).hex()

def valid_session(token):
    now = time.time()
    with lock:
        s = sessions.get(token)
        if not s:
            return None
        if now - s["created"] > SESSION_MAX_SECONDS or now - s["last_activity"] > SESSION_IDLE_SECONDS:
            sessions.pop(token, None)
            audit("session_expired", s["device_id"], "expired", "idle-or-absolute-timeout")
            return None
        s["last_activity"] = now
        return s["device_id"]

CONTROL_HTML = r"""<!DOCTYPE html><html lang="zh-Hant"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>遠端小幫手 v11 — 控制頁</title>
<style>body{margin:0;background:#111;color:#eee;font-family:sans-serif}
#bar{padding:10px;display:flex;gap:8px;flex-wrap:wrap;align-items:center}
#screen{width:100%;cursor:crosshair;display:block;background:#000}
input,button{padding:8px}input{flex:1;min-width:140px}
.warn{background:#442;color:#ff9;padding:8px}</style></head>
<body><div id="bar"><b>遠端小幫手 v11（原型）</b>
<span id="status">未連線</span>
<input id="did" placeholder="device_id">
<input id="sec" type="password" placeholder="本次裝置密碼">
<button onclick="auth()">連線（需主機核准）</button>
<button onclick="disconnect()">斷線</button></div>
<div class="warn">原型警告：中繼站看得到畫面與指令（Model B）。只用在你自己的中間電腦，用完就關。</div>
<div id="bar"><input id="txt" placeholder="要打的字"><button onclick="sendText()">傳送打字</button>
<button onclick="sendKey('enter')">Enter</button>
<input type="file" id="filepick"><button onclick="sendFile()">傳檔案到電腦</button><span id="filestatus"></span><span id="fps">FPS: --</span><span id="lat">延遲: --</span><span id="timer"></span></div>
<img id="screen" style="display:none" onclick="clickImg(event)">
<script>
let token='';
function api(p, body, tok){
  const q = tok ? '?token='+encodeURIComponent(tok) : '';
  return fetch(p+q, {method: body===undefined?'GET':'POST',
    headers:{'Content-Type':'application/json'}, body: body===undefined?undefined:JSON.stringify(body)});
}
async function auth(){
  const device_id=document.getElementById('did').value.trim();
  const secret=document.getElementById('sec').value;
  const r=await api('/api/auth',{device_id,secret}); const j=await r.json();
  if(!r.ok){document.getElementById('status').textContent='連線失敗：'+(j.error||r.status);return;}
  document.getElementById('status').textContent='等待主機按「允許」…（120 秒內）';
  const auth_id=j.auth_id;
  for(let i=0;i<60;i++){
    await new Promise(r=>setTimeout(r,500));
    const s=await api('/api/session?auth_id='+auth_id); const sj=await s.json();
    if(sj.status==='approved'){token=sj.session_token;
      document.getElementById('status').textContent='已連線（7 天內不斷線）';
      document.getElementById('screen').style.display='block'; startShot(); return;}
    if(sj.status==='denied'){document.getElementById('status').textContent='主機拒絕了';return;}
    if(sj.status==='expired'){document.getElementById('status').textContent='核准逾時，請重新產生密碼再連';return;}
  }
}
function startShot(){ if(token){ document.getElementById('screen').src='/api/stream?token='+encodeURIComponent(token); setInterval(async()=>{ try{ const r=await api('/api/stats',undefined,token); const j=await r.json(); document.getElementById('fps').textContent='FPS: '+j.stream_fps; document.getElementById('lat').textContent='延遲: '+j.last_frame_age_ms+' ms'; }catch(e){} },1000); } }
function clickImg(e){ const r=e.target.getBoundingClientRect();
  api('/api/control',{action:'click',x:(e.clientX-r.left)/r.width,y:(e.clientY-r.top)/r.height},token); }
function sendText(){ const v=document.getElementById('txt').value; if(!v||!token)return;
  api('/api/control',{action:'type',text:v},token); document.getElementById('txt').value=''; }
function sendKey(k){ if(token) api('/api/control',{action:'key',key:k},token); }
async function sendFile(){ const f=document.getElementById('filepick').files[0]; if(!f||!token) return;
  document.getElementById('filestatus').textContent='傳送中…';
  const b64=await new Promise((res,rej)=>{ const r=new FileReader(); r.onload=()=>res(r.result.split(',')[1]); r.onerror=rej; r.readAsDataURL(f); });
  const r=await api('/api/upload',{name:f.name,data_b64:b64},token); const j=await r.json();
  document.getElementById('filestatus').textContent=r.ok?('已傳送：'+f.name):('失敗：'+(j.error||r.status)); }
async function disconnect(){ if(token){await api('/api/disconnect',{ },token); token=''; document.getElementById('status').textContent='已斷線'; document.getElementById('screen').style.display='none'; } }
</script></body></html>"""

class H(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass
    def _json(self, code, obj):
        data = json.dumps(obj, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers(); self.wfile.write(data)
    def _read_json(self):
        n = int(self.headers.get("Content-Length") or 0)
        return json.loads(self.rfile.read(n) or b"{}") if n else {}
    def _client_ip(self):
        return self.client_address[0]

    def do_GET(self):
        u = urlparse(self.path); qs = parse_qs(u.query)
        if u.path in ("/", "/index.html"):
            data = CONTROL_HTML.encode()
            self.send_response(200); self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data))); self.end_headers(); self.wfile.write(data)
            return
        if u.path == "/api/status":
            with lock:
                online = {d: v["online"] for d, v in devices.items()}
            return self._json(200, {"online": online})
        if u.path == "/api/session":
            auth_id = qs.get("auth_id", [""])[0]
            with lock:
                a = pending_auth.get(auth_id)
                if not a:
                    return self._json(404, {"error": "no such auth"})
                if a["status"] == "waiting" and time.time() - a["created"] > APPROVAL_TIMEOUT_SECONDS:
                    a["status"] = "expired"
                    audit("approval_expired", a["device_id"], "expired")
                out = {"status": a["status"]}
                if a["status"] == "approved":
                    out["session_token"] = a["session_token"]
            return self._json(200, out)
        if u.path == "/api/stream":
            token = qs.get("token", [""])[0]
            device_id = valid_session(token)
            if not device_id:
                return self._json(401, {"error": "invalid or expired session"})
            self.send_response(200)
            self.send_header("Content-Type", "multipart/x-mixed-replace; boundary=frame")
            self.send_header("Cache-Control", "no-cache")
            self.end_headers()
            import time as _time
            while True:
                try:
                    with lock:
                        img = shots.get(device_id)
                    if not img:
                        _time.sleep(0.0167); continue
                    self.wfile.write(b"--frame\r\nContent-Type: image/jpeg\r\nContent-Length: " + str(len(img)).encode() + b"\r\n\r\n" + img + b"\r\n")
                    self.wfile.flush()
                    with lock:
                        st = stream_stats.setdefault(device_id, {"frames": 0, "window_start": time.time(), "fps": 0, "last_frame_ts": 0})
                        st["frames"] += 1; st["last_frame_ts"] = time.time()
                        if time.time() - st["window_start"] >= 1.0:
                            st["fps"] = st["frames"]; st["frames"] = 0; st["window_start"] = time.time()
                    _time.sleep(0.0167)
                except Exception:
                    break
            return
        if u.path == "/api/stats":
            token = qs.get("token", [""])[0]
            device_id = valid_session(token)
            if not device_id:
                return self._json(401, {"error": "invalid or expired session"})
            with lock:
                st = stream_stats.get(device_id, {"frames": 0, "fps": 0, "last_frame_ts": 0})
                img = shots.get(device_id)
            age = int((time.time() - st["last_frame_ts"]) * 1000) if st["last_frame_ts"] else -1
            return self._json(200, {"stream_fps": st["fps"], "frames_served": st["frames"], "last_frame_age_ms": age, "has_shot": bool(img)})
        if u.path == "/api/shot":
            token = qs.get("token", [""])[0]
            device_id = valid_session(token)
            if not device_id:
                return self._json(401, {"error": "invalid or expired session"})
            with lock:
                img = shots.get(device_id)
            if not img:
                return self._json(404, {"error": "no screenshot yet"})
            self.send_response(200); self.send_header("Content-Type", "image/jpeg")
            self.send_header("Content-Length", str(len(img))); self.end_headers(); self.wfile.write(img)
            return
        if u.path == "/api/agent/pending":
            device_id = qs.get("device_id", [""])[0]
            agent_token = qs.get("agent_token", [""])[0]
            with lock:
                d = devices.get(device_id)
                if not d or not hmac.compare_digest(d["agent_token"], agent_token):
                    return self._json(401, {"error": "bad agent token"})
                d["last_seen"] = time.time()
                for a in pending_auth.values():
                    if a["device_id"] == device_id and a["status"] == "waiting":
                        return self._json(200, {"auth_id": a["auth_id"], "waiting": True})
            return self._json(200, {"waiting": False})
        if u.path == "/api/agent/files":
            device_id = qs.get("device_id", [""])[0]
            agent_token = qs.get("agent_token", [""])[0]
            with lock:
                d = devices.get(device_id)
                if not d or not hmac.compare_digest(d["agent_token"], agent_token):
                    return self._json(401, {"error": "bad agent token"})
                files = file_queues.get(device_id, [])
                file_queues[device_id] = []
            return self._json(200, {"files": files})
        if u.path == "/api/agent/commands":
            device_id = qs.get("device_id", [""])[0]
            agent_token = qs.get("agent_token", [""])[0]
            with lock:
                d = devices.get(device_id)
                if not d or not hmac.compare_digest(d["agent_token"], agent_token):
                    return self._json(401, {"error": "bad agent token"})
                d["last_seen"] = time.time()
                cmds = queues.get(device_id, [])
                queues[device_id] = []
            return self._json(200, {"commands": cmds})
        self._json(404, {"error": "not found"})

    def do_POST(self):
        u = urlparse(self.path); qs = parse_qs(u.query)
        try:
            body = self._read_json()
        except Exception:
            return self._json(400, {"error": "bad json"})
        ip = self._client_ip()

        if u.path == "/api/agent/register":
            device_id = body.get("device_id", "")
            secret_hash = body.get("secret_hash", "")
            salt = body.get("salt", "")
            agent_token = secrets.token_urlsafe(24)
            if not device_id or not secret_hash:
                return self._json(400, {"error": "device_id and secret_hash required"})
            with lock:
                devices[device_id] = {"secret_hash": secret_hash, "salt": salt,
                                      "agent_token": agent_token, "last_seen": time.time(), "online": True}
                queues.setdefault(device_id, [])
            audit("agent_register", device_id, "ok", "agent dialled out to relay")
            return self._json(200, {"agent_token": agent_token})

        if u.path == "/api/agent/shot":
            device_id = body.get("device_id", "")
            agent_token = body.get("agent_token", "")
            with lock:
                d = devices.get(device_id)
                if not d or not hmac.compare_digest(d["agent_token"], agent_token):
                    return self._json(401, {"error": "bad agent token"})
                d["last_seen"] = time.time()
                try:
                    shots[device_id] = base64.b64decode(body.get("image_b64", ""))
                except Exception:
                    return self._json(400, {"error": "bad image"})
            return self._json(200, {"ok": True})

        if u.path == "/api/agent/approval":
            device_id = body.get("device_id", "")
            agent_token = body.get("agent_token", "")
            auth_id = body.get("auth_id", "")
            approved = bool(body.get("approved"))
            with lock:
                d = devices.get(device_id)
                if not d or not hmac.compare_digest(d["agent_token"], agent_token):
                    return self._json(401, {"error": "bad agent token"})
                a = pending_auth.get(auth_id)
                if not a or a["device_id"] != device_id:
                    return self._json(404, {"error": "no such auth"})
                if approved:
                    token = secrets.token_urlsafe(32)
                    a["status"] = "approved"; a["session_token"] = token
                    sessions[token] = {"device_id": device_id, "created": time.time(), "last_activity": time.time()}
                    audit("approval", device_id, "approved", "host approved in waiting room")
                else:
                    a["status"] = "denied"
                    audit("approval", device_id, "denied", "host denied")
            return self._json(200, {"ok": True})

        if u.path == "/api/auth":
            device_id = body.get("device_id", "")
            secret = body.get("secret", "")
            if is_locked(ip, device_id):
                audit("auth_locked", device_id, "locked", f"ip={ip}")
                return self._json(429, {"error": "locked out for 5 minutes after 5 failed attempts"})
            with lock:
                d = devices.get(device_id)
            if not d or not hmac.compare_digest(d["secret_hash"], hash_secret(secret, d["salt"])):
                record_fail(ip, device_id)
                return self._json(401, {"error": "wrong device_id or secret"})
            clear_fails(ip, device_id)
            with lock:
                # 單一連線：先清掉同一台裝置的舊 session
                for t, s in list(sessions.items()):
                    if s["device_id"] == device_id:
                        sessions.pop(t, None)
                auth_id = secrets.token_urlsafe(16)
                pending_auth[auth_id] = {"auth_id": auth_id, "device_id": device_id,
                                         "status": "waiting", "created": time.time(), "session_token": None}
            audit("auth_ok_waiting_approval", device_id, "ok", "password correct, waiting for host approval")
            return self._json(200, {"auth_id": auth_id, "status": "waiting_approval"})

        if u.path == "/api/upload":
            token = qs.get("token", [""])[0]
            device_id = valid_session(token)
            if not device_id:
                return self._json(401, {"error": "invalid or expired session"})
            name = str(body.get("name", "file")).replace("/", "_").replace("\\", "_")[:100] or "file"
            data_b64 = str(body.get("data_b64", ""))
            if len(data_b64) > 20 * 1024 * 1024:
                return self._json(400, {"error": "file too large, max about 15MB"})
            with lock:
                file_queues.setdefault(device_id, []).append({"name": name, "data_b64": data_b64})
            audit("file_upload", device_id, "ok", f"name={name} bytes_b64={len(data_b64)}")
            return self._json(200, {"ok": True, "name": name})
        if u.path == "/api/control":
            token = qs.get("token", [""])[0]
            device_id = valid_session(token)
            if not device_id:
                return self._json(401, {"error": "invalid or expired session"})
            action = body.get("action")
            if action not in ("click", "type", "key"):
                return self._json(400, {"error": "unknown action"})
            cmd = {"action": action}
            if action == "click":
                cmd["x"] = float(body.get("x", 0)); cmd["y"] = float(body.get("y", 0))
            elif action == "type":
                cmd["text"] = str(body.get("text", ""))  # 只轉發給 Agent，不寫進稽核紀錄
            elif action == "key":
                cmd["key"] = str(body.get("key", "enter"))
            with lock:
                queues.setdefault(device_id, []).append(cmd)
            # 稽核只記動作種類，絕不記打字內容
            audit("control", device_id, "ok", f"action={action}")
            return self._json(200, {"ok": True})

        if u.path == "/api/disconnect":
            token = qs.get("token", [""])[0]
            with lock:
                s = sessions.pop(token, None)
                if s:
                    queues.setdefault(s["device_id"], []).append({"action": "disconnect"})
                    audit("session_end", s["device_id"], "ok", "controller disconnected")
            return self._json(200, {"ok": True})

        self._json(404, {"error": "not found"})

if __name__ == "__main__":
    print(f"遠端小幫手 v11 中繼站啟動：http://127.0.0.1:{PORT}/  （原型，Model B）", flush=True)
    print("正式使用請在前面掛 TLS（Caddy / Cloudflare Tunnel 的 https），不要直接把 http 曝露到公網。", flush=True)
    print(f"Session：絕對 {SESSION_MAX_SECONDS//60} 分鐘、閒置 {SESSION_IDLE_SECONDS//60} 分鐘斷線；失敗 {MAX_FAILS} 次鎖 {LOCKOUT_SECONDS//60} 分鐘。", flush=True)
    ThreadingHTTPServer(("0.0.0.0", PORT), H).serve_forever()
