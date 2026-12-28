from concurrent.futures import ThreadPoolExecutor
import base64
import html
import ipaddress
import json
import os
import re
import socket
import threading
import time
import uuid
from urllib.parse import quote, urljoin, urlparse

from flask import Flask, Response, jsonify, redirect, request, stream_with_context
import requests
from requests.adapters import HTTPAdapter
from werkzeug.middleware.proxy_fix import ProxyFix

try:
    from pyngrok import ngrok
except ImportError:
    ngrok = None

app = Flask(__name__)
app.config["MAX_CONTENT_LENGTH"] = 12 * 1024 * 1024
# التعرّف الصحيح على بروتوكول HTTPS والنطاق خلف خادم Railway العكسي
app.wsgi_app = ProxyFix(app.wsgi_app, x_for=1, x_proto=1, x_host=1, x_prefix=1)

PORT = int(os.environ.get("PORT", 5000))
PROXY_PIN = os.environ.get("PROXY_PIN", "").strip()

# ==============================================================================
# إعدادات مفاتيح Gemini API — أضف مفاتيحك هنا مباشرة داخل الكود
# أو عبر متغير البيئة GEMINI_API_KEYS / GEMINI_API_KEY في إعدادات Railway.
# (تنبيه: إذا كان مستودع GitHub عاماً Public، يفضّل وضع المفاتيح في Railway
#  Variables أو تحويل المستودع إلى Private حتى لا يتم حظر المفاتيح تلقائياً.)
# مثال:
# GEMINI_API_KEYS = [
#     "AIzaSyFirstKeyHere",
#     "AIzaSySecondKeyHere",
# ]
# ==============================================================================
GEMINI_API_KEYS = [
    # "AIzaSy...",
]

GEMINI_MODEL = os.environ.get("GEMINI_MODEL", "gemini-3.5-flash-lite").strip() or "gemini-3.5-flash-lite"

MAX_SESSIONS = 60
SESSION_TTL = 3600 * 2
SESSIONS = {}
SESSIONS_LOCK = threading.Lock()
PLACEHOLDER_SALT = uuid.uuid4().hex[:12]

# جلسة HTTP دائمة مع Gemini لتقليل زمن الاتصال (Keep-Alive Pooling)
GEMINI_HTTP = requests.Session()
_gemini_adapter = HTTPAdapter(pool_connections=16, pool_maxsize=16)
GEMINI_HTTP.mount("https://", _gemini_adapter)
GEMINI_HTTP.mount("http://", _gemini_adapter)

_KEY_ROTATION_LOCK = threading.Lock()
_KEY_ROTATION_INDEX = 0

SKIP_REWRITE_HOSTS = {
    "www.w3.org",
    "w3.org",
    "schemas.openxmlformats.org",
    "schemas.microsoft.com",
    "ns.adobe.com",
    "purl.org",
    "localhost",
    "127.0.0.1",
}

HOP_BY_HOP_HEADERS = {
    "connection",
    "keep-alive",
    "proxy-authenticate",
    "proxy-authorization",
    "te",
    "trailers",
    "transfer-encoding",
    "upgrade",
    "content-encoding",
    "content-length",
    "strict-transport-security",
    "content-security-policy",
    "content-security-policy-report-only",
    "x-frame-options",
    "cross-origin-opener-policy",
    "cross-origin-embedder-policy",
    "cross-origin-resource-policy",
}

FRAME_GUARD_TEMPLATE = """
<script>
(function() {
  if (window._pxGuard) return;
  window._pxGuard = true;
  var PX_PREFIX = __PX_PREFIX__;
  var REAL_ORIGIN = __REAL_ORIGIN__;
  window._pxRealUrl = __REAL_URL__;

  var origPushState = history.pushState ? history.pushState.bind(history) : null;
  var origReplaceState = history.replaceState ? history.replaceState.bind(history) : null;

  // استعادة المسار الحقيقي في المتصفح حتى تعمل تطبيقات SPA (Vue/React) بشكل سليم
  (function restoreRealPath() {
    if (!origReplaceState) return;
    var p = location.pathname;
    var m = p.match(/^\\/p\\/(https?)\\/([^/]+)(\\/.*)?$/);
    if (m) {
      var realPath = (m[3] || '/') + location.search + location.hash;
      try {
        origReplaceState(history.state, '', realPath);
      } catch (e) {}
    }
  })();

  function toProxyUrl(raw) {
    if (!raw || typeof raw !== 'string') return raw;
    var s = raw.trim();
    if (!s) return raw;
    if (s.startsWith('/p/') || s.startsWith('/proxy-') || s.startsWith('/go?')) return s;
    if (s.startsWith('#') || s.startsWith('javascript:') || s.startsWith('data:') || s.startsWith('blob:') || s.startsWith('mailto:') || s.startsWith('tel:')) return raw;
    if (s.startsWith(location.origin + '/p/') || s.startsWith(location.origin + '/proxy-') || s.startsWith(location.origin + '/go?')) return s;
    if (s.startsWith(location.origin + '/')) {
      return PX_PREFIX + s.slice(location.origin.length);
    }
    if (s.startsWith('//')) s = 'https:' + s;
    if (s.startsWith('http://') || s.startsWith('https://')) {
      try {
        var u = new URL(s);
        if (u.hostname === 'localhost' || u.hostname === '127.0.0.1') return s;
        return '/p/' + u.protocol.replace(':', '') + '/' + u.host + u.pathname + u.search + u.hash;
      } catch (e) {
        return '/go?url=' + encodeURIComponent(s);
      }
    }
    if (s.startsWith('/')) {
      return PX_PREFIX + s;
    }
    try {
      var baseReal = window._pxRealUrl || (REAL_ORIGIN + location.pathname);
      var resolved = new URL(s, baseReal);
      if (resolved.protocol === 'http:' || resolved.protocol === 'https:') {
        return '/p/' + resolved.protocol.replace(':', '') + '/' + resolved.host + resolved.pathname + resolved.search + resolved.hash;
      }
    } catch (e) {}
    return raw;
  }

  function toRealPath(url) {
    if (typeof url !== 'string') return url;
    if (url.startsWith(location.origin + '/p/')) url = url.slice(location.origin.length);
    var m = url.match(/^\\/p\\/(https?)\\/([^/]+)(\\/.*)?$/);
    if (m && (m[1] + '://' + m[2]) === REAL_ORIGIN) {
      return m[3] || '/';
    }
    return url;
  }

  if (origPushState) {
    history.pushState = function(state, title, url) {
      if (typeof url === 'string') {
        url = toRealPath(url);
        try { window._pxRealUrl = new URL(url, REAL_ORIGIN + location.pathname).href; } catch (e) {}
      }
      return origPushState(state, title, url);
    };
  }
  if (origReplaceState) {
    history.replaceState = function(state, title, url) {
      if (typeof url === 'string') {
        url = toRealPath(url);
        try { window._pxRealUrl = new URL(url, REAL_ORIGIN + location.pathname).href; } catch (e) {}
      }
      return origReplaceState(state, title, url);
    };
  }

  try {
    ['assign', 'replace'].forEach(function(fn) {
      var orig = Location.prototype[fn];
      if (!orig) return;
      Location.prototype[fn] = function(url) {
        if (typeof url === 'string') url = toProxyUrl(url);
        return orig.call(this, url);
      };
    });
  } catch (e) {}

  if (window.fetch) {
    var origFetch = window.fetch;
    window.fetch = function(input, init) {
      if (typeof input === 'string') {
        input = toProxyUrl(input);
      } else if (input && input.url) {
        var mapped = toProxyUrl(input.url);
        if (mapped !== input.url) {
          try { input = new Request(mapped, input); } catch (e) {}
        }
      }
      return origFetch.call(this, input, init);
    };
  }

  if (navigator.sendBeacon) {
    var origBeacon = navigator.sendBeacon.bind(navigator);
    navigator.sendBeacon = function(url, data) {
      if (typeof url === 'string') url = toProxyUrl(url);
      return origBeacon(url, data);
    };
  }

  try {
    if (navigator.serviceWorker && navigator.serviceWorker.register) {
      navigator.serviceWorker.register = function() {
        return Promise.reject(new Error('ServiceWorker disabled in proxy'));
      };
    }
  } catch (e) {}

  var origXhrOpen = XMLHttpRequest.prototype.open;
  XMLHttpRequest.prototype.open = function(method, url) {
    var args = Array.prototype.slice.call(arguments);
    if (typeof url === 'string') args[1] = toProxyUrl(url);
    return origXhrOpen.apply(this, args);
  };

  var origSetAttr = Element.prototype.setAttribute;
  Element.prototype.setAttribute = function(name, value) {
    if (typeof name === 'string' && typeof value === 'string') {
      var nl = name.toLowerCase();
      if (nl === 'href' || nl === 'src' || nl === 'action') {
        value = toProxyUrl(value);
      } else if (nl === 'target') {
        var vl = value.toLowerCase();
        if (vl === '_blank' || vl === '_top' || vl === '_parent') value = '_self';
      }
    }
    return origSetAttr.call(this, name, value);
  };

  function patchProp(proto, prop) {
    try {
      var desc = Object.getOwnPropertyDescriptor(proto, prop);
      if (desc && desc.set && desc.get && desc.configurable) {
        Object.defineProperty(proto, prop, {
          configurable: true,
          enumerable: desc.enumerable,
          get: function() { return desc.get.call(this); },
          set: function(v) { return desc.set.call(this, typeof v === 'string' ? toProxyUrl(v) : v); }
        });
      }
    } catch (e) {}
  }
  patchProp(HTMLAnchorElement.prototype, 'href');
  patchProp(HTMLFormElement.prototype, 'action');
  patchProp(HTMLIFrameElement.prototype, 'src');
  patchProp(HTMLScriptElement.prototype, 'src');
  patchProp(HTMLImageElement.prototype, 'src');
  patchProp(HTMLLinkElement.prototype, 'href');

  var origOpen = window.open;
  window.open = function(url) {
    if (url) {
      location.href = toProxyUrl(url);
      return window;
    }
    return origOpen ? origOpen.apply(window, arguments) : null;
  };

  var origFormSubmit = HTMLFormElement.prototype.submit;
  HTMLFormElement.prototype.submit = function() {
    var act = this.getAttribute('action');
    if (act) this.setAttribute('action', toProxyUrl(act));
    return origFormSubmit.apply(this, arguments);
  };

  document.addEventListener('submit', function(e) {
    var f = e.target;
    if (!f || !f.getAttribute) return;
    var t = (f.getAttribute('target') || '').toLowerCase();
    if (t === '_blank' || t === '_top' || t === '_parent') f.setAttribute('target', '_self');
    var act = f.getAttribute('action');
    if (act) f.setAttribute('action', toProxyUrl(act));
  }, true);

  document.addEventListener('click', function(e) {
    var a = e.target && e.target.closest ? e.target.closest('a') : null;
    if (!a) return;
    var t = (a.getAttribute('target') || '').toLowerCase();
    if (t === '_blank' || t === '_top' || t === '_parent') {
      a.setAttribute('target', '_self');
    }
    var href = a.getAttribute('href') || '';
    var mapped = toProxyUrl(href);
    if (mapped !== href) {
      e.preventDefault();
      location.href = mapped;
    }
  }, true);
})();
</script>
"""


def build_frame_guard_script(current_prefix, real_origin, real_url):
    return (
        FRAME_GUARD_TEMPLATE
        .replace("__PX_PREFIX__", json.dumps(current_prefix))
        .replace("__REAL_ORIGIN__", json.dumps(real_origin))
        .replace("__REAL_URL__", json.dumps(real_url))
    )


def get_proxy_origin():
    proto = (request.headers.get("X-Forwarded-Proto") or request.scheme or "https").split(",")[0].strip() or "https"
    host = (request.headers.get("X-Forwarded-Host") or request.host).split(",")[0].strip() or request.host
    return f"{proto}://{host}", host


def get_local_ips():
    ips = set()
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ips.add(s.getsockname()[0])
        s.close()
    except Exception:
        pass
    try:
        for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            ip = info[4][0]
            if not ip.startswith("127."):
                ips.add(ip)
    except Exception:
        pass
    return sorted(ips) or ["127.0.0.1"]


def get_client_session():
    now = time.time()
    sid = request.cookies.get("proxy_sid")
    with SESSIONS_LOCK:
        expired = [k for k, v in SESSIONS.items() if now - v["last_used"] > SESSION_TTL]
        for k in expired:
            SESSIONS[k]["session"].close()
            del SESSIONS[k]

        if not sid or sid not in SESSIONS:
            if len(SESSIONS) >= MAX_SESSIONS:
                oldest = min(SESSIONS.items(), key=lambda item: item[1]["last_used"])[0]
                SESSIONS[oldest]["session"].close()
                del SESSIONS[oldest]
            sid = uuid.uuid4().hex
            sess = requests.Session()
            adapter = HTTPAdapter(pool_connections=20, pool_maxsize=20)
            sess.mount("https://", adapter)
            sess.mount("http://", adapter)
            sess.headers.update({
                "User-Agent": (
                    "Mozilla/5.0 (Linux; Android 13) AppleWebKit/537.36 "
                    "(KHTML, like Gecko) Chrome/124.0.0.0 Mobile Safari/537.36"
                )
            })
            SESSIONS[sid] = {"session": sess, "last_used": now}
        else:
            SESSIONS[sid]["last_used"] = now
        return sid, SESSIONS[sid]["session"]


def get_ordered_gemini_keys(user_supplied_key=""):
    """Collect Gemini keys from UI input, in-code GEMINI_API_KEYS, and env vars, rotated round-robin."""
    global _KEY_ROTATION_INDEX

    raw_candidates = []
    if user_supplied_key:
        for part in re.split(r"[\s,;]+", user_supplied_key.strip()):
            if part:
                raw_candidates.append(part)

    code_keys = []
    for item in GEMINI_API_KEYS:
        k = (item or "").strip()
        if k and not k.startswith("#"):
            code_keys.append(k)

    env_multi = os.environ.get("GEMINI_API_KEYS", "")
    if env_multi:
        for part in re.split(r"[\s,;]+", env_multi.strip()):
            if part:
                code_keys.append(part)

    env_single = os.environ.get("GEMINI_API_KEY", "").strip()
    if env_single:
        code_keys.append(env_single)

    if len(code_keys) > 1:
        with _KEY_ROTATION_LOCK:
            start = _KEY_ROTATION_INDEX % len(code_keys)
            _KEY_ROTATION_INDEX = (_KEY_ROTATION_INDEX + 1) % len(code_keys)
        code_keys = code_keys[start:] + code_keys[:start]

    merged = []
    seen = set()
    for k in raw_candidates + code_keys:
        if k and k not in seen:
            seen.add(k)
            merged.append(k)
    return merged


def normalize_url(raw_url):
    url = (raw_url or "").strip()
    if not url:
        return ""
    m = re.match(r"^/p/(https?)/([^/]+)(/.*)?$", url)
    if m:
        return f"{m.group(1)}://{m.group(2)}{m.group(3) or '/'}"
    if url.startswith("//"):
        url = "https:" + url
    elif not url.startswith(("http://", "https://")):
        url = "https://" + url
    return url


def is_safe_target(url):
    try:
        parsed = urlparse(url)
        if parsed.scheme not in ("http", "https") or not parsed.hostname:
            return False
        host = parsed.hostname.lower()
        if host in ("localhost", "localhost.localdomain"):
            return False
        try:
            ip = ipaddress.ip_address(host)
            if ip.is_loopback or ip.is_link_local or ip.is_unspecified:
                return False
        except ValueError:
            pass
        return True
    except Exception:
        return False


def to_proxy_path(abs_url):
    p = urlparse(abs_url)
    if p.scheme not in ("http", "https") or not p.netloc:
        return abs_url
    res = f"/p/{p.scheme}/{p.netloc}{p.path or '/'}"
    if p.query:
        res += f"?{p.query}"
    if p.fragment:
        res += f"#{p.fragment}"
    return res


def rewrite_urls_in_text(text, proxy_origin, proxy_host):
    def repl_plain(m):
        scheme, host = m.group(1), m.group(2)
        if host.lower() in SKIP_REWRITE_HOSTS or host == proxy_host:
            return m.group(0)
        return f"{proxy_origin}/p/{scheme}/{host}"

    text = re.sub(
        r'(?<![/\\a-zA-Z0-9])(https?)://([a-zA-Z0-9.-]+(?::\d+)?)',
        repl_plain,
        text,
    )

    escaped_origin = proxy_origin.replace("/", r"\/")

    def repl_escaped(m):
        scheme, host = m.group(1), m.group(2)
        if host.lower() in SKIP_REWRITE_HOSTS or host == proxy_host:
            return m.group(0)
        return rf"{escaped_origin}\/p\/{scheme}\/{host}"

    text = re.sub(
        r'(?<![/\\a-zA-Z0-9])(https?):\\/\\/([a-zA-Z0-9.-]+(?::\d+)?)',
        repl_escaped,
        text,
    )
    return text


def rewrite_js(js_text, proxy_origin, proxy_host):
    js_text = rewrite_urls_in_text(js_text, proxy_origin, proxy_host)
    js_text = re.sub(r'\b(top|parent)\s*\.\s*location\b', 'window.location', js_text)
    return js_text


def unrewrite_inbound(text, proxy_origin):
    if not text:
        return text
    esc_origin = re.escape(proxy_origin)
    text = re.sub(rf"{esc_origin}/p/(https?)/", r"\1://", text)
    escaped_origin_json = re.escape(proxy_origin.replace("/", r"\/"))
    text = re.sub(rf"{escaped_origin_json}\\/p\\/(https?)\\/", r"\1:\/\/", text)
    enc_origin = re.escape(quote(proxy_origin, safe=""))
    text = re.sub(rf"{enc_origin}%2Fp%2F(https?)%2F", r"\1%3A%2F%2F", text, flags=re.IGNORECASE)
    return text


def rewrite_css(css_text, current_prefix, real_url=None):
    """Rewrite CSS url() and @import references against the original stylesheet URL."""
    def map_css_url(value):
        value = value.strip().strip("\"'")
        if not value or value.startswith(("data:", "blob:", "#", "/p/")):
            return value
        if value.startswith("//"):
            value = "https:" + value
        if value.startswith(("http://", "https://")):
            return to_proxy_path(value)
        if value.startswith("/"):
            return current_prefix + value
        return to_proxy_path(urljoin(real_url, value)) if real_url else value

    css_text = re.sub(
        r'url\(\s*(["\']?)([^)"\']+)\1\s*\)',
        lambda m: "url(" + (m.group(1) or "") + map_css_url(m.group(2)) + (m.group(1) or "") + ")",
        css_text, flags=re.IGNORECASE
    )
    css_text = re.sub(
        r'(@import\s+)(["\'])([^"\']+)\2',
        lambda m: m.group(1) + m.group(2) + map_css_url(m.group(3)) + m.group(2),
        css_text, flags=re.IGNORECASE
    )
    css_text = re.sub(
        r'(@import\s+)url\(\s*(["\']?)([^)"\']+)\2\s*\)',
        lambda m: m.group(1) + "url(" + (m.group(2) or "") + map_css_url(m.group(3)) + (m.group(2) or "") + ")",
        css_text, flags=re.IGNORECASE
    )
    return css_text


def rewrite_tag_attrs(fragment, current_prefix, real_url=None):
    def map_url_val(val):
        if not val or val.startswith(("/p/", "/proxy-", "/go?", "#", "javascript:", "data:", "blob:", "mailto:", "tel:")):
            return val
        if val.startswith("//"):
            val = "https:" + val
        if val.startswith(("http://", "https://")):
            p = urlparse(val)
            if p.hostname and p.hostname.lower() in SKIP_REWRITE_HOSTS:
                return val
            return to_proxy_path(val)
        if val.startswith("/"):
            return current_prefix + val
        if real_url:
            return to_proxy_path(urljoin(real_url, val))
        return val

    fragment = re.sub(
        r'\s+integrity\s*=\s*(?:(["\'])[^"\']*\1|[^\s"\'=<>`]+)',
        "",
        fragment,
        flags=re.IGNORECASE,
    )

    fragment = re.sub(
        r'\b(href|action|src|poster|data-src)\s*=\s*(["\'])([^"\']*)\2',
        lambda m: f"{m.group(1)}={m.group(2)}{map_url_val(m.group(3).strip())}{m.group(2)}",
        fragment,
        flags=re.IGNORECASE,
    )

    fragment = re.sub(
        r'\b(href|action|src|poster|data-src)\s*=\s*(?!["\'])([^\s"\'=<>`]+)',
        lambda m: f'{m.group(1)}="{map_url_val(m.group(2).strip())}"',
        fragment,
        flags=re.IGNORECASE,
    )

    def repl_srcset(m):
        q, val = m.group(1), m.group(2)
        parts = []
        for item in val.split(","):
            item_s = item.strip()
            if not item_s:
                continue
            tokens = item_s.split(None, 1)
            u = map_url_val(tokens[0])
            parts.append(f"{u} {tokens[1]}" if len(tokens) > 1 else u)
        return f'srcset={q}{", ".join(parts)}{q}'

    fragment = re.sub(r'\bsrcset\s*=\s*(["\'])([^"\']+)\1', repl_srcset, fragment, flags=re.IGNORECASE)

    fragment = re.sub(
        r'\btarget\s*=\s*(?:(["\'])_(?:blank|top|parent)\1|_(?:blank|top|parent)\b)',
        'target="_self"',
        fragment,
        flags=re.IGNORECASE,
    )
    # Rewrite inline style attributes, not only external stylesheets.
    fragment = re.sub(
        r"\bstyle\s*=\s*([\"'])(.*?)\1",
        lambda m: "style=" + m.group(1) + rewrite_css(m.group(2), current_prefix, real_url) + m.group(1),
        fragment, flags=re.IGNORECASE | re.DOTALL
    )
    return fragment


def rewrite_html(html_text, scheme, netloc, real_url, proxy_origin, proxy_host):
    current_prefix = f"/p/{scheme}/{netloc}"
    real_origin = f"{scheme}://{netloc}"
    scripts = []
    styles = []

    def save_script(m):
        scripts.append((m.group(1), m.group(2), m.group(3)))
        return f"__PX_SCR_{PLACEHOLDER_SALT}_{len(scripts)-1}__"

    def save_style(m):
        styles.append((m.group(1), m.group(2), m.group(3)))
        return f"__PX_STY_{PLACEHOLDER_SALT}_{len(styles)-1}__"

    html_text = re.sub(r"(<script\b[^>]*>)(.*?)(</script>)", save_script, html_text, flags=re.IGNORECASE | re.DOTALL)
    html_text = re.sub(r"(<style\b[^>]*>)(.*?)(</style>)", save_style, html_text, flags=re.IGNORECASE | re.DOTALL)

    html_text = re.sub(r"<base\b[^>]*>", "", html_text, flags=re.IGNORECASE)
    html_text = re.sub(
        r'<meta\b[^>]*http-equiv\s*=\s*["\']?(?:content-security-policy|x-frame-options)[^>]*>',
        "",
        html_text,
        flags=re.IGNORECASE,
    )

    def repl_refresh(m):
        full = m.group(0)
        url_val = m.group(2).strip()
        if url_val.startswith("//"):
            url_val = "https:" + url_val
        if url_val.startswith(("http://", "https://")):
            new_u = to_proxy_path(url_val)
        elif url_val.startswith("/") and not url_val.startswith("/p/"):
            new_u = current_prefix + url_val
        else:
            return full
        return full.replace(m.group(2), new_u)

    html_text = re.sub(
        r'(<meta\b[^>]*http-equiv\s*=\s*["\']?refresh[^>]*content\s*=\s*["\'][^"\']*?\burl\s*=\s*)([^"\';\s]+)',
        repl_refresh,
        html_text,
        flags=re.IGNORECASE,
    )

    html_text = rewrite_tag_attrs(html_text, current_prefix, real_url)

    for idx, (open_tag, body, close_tag) in enumerate(scripts):
        open_tag = rewrite_tag_attrs(open_tag, current_prefix, real_url)
        if body.strip():
            body = rewrite_js(body, proxy_origin, proxy_host)
        html_text = html_text.replace(
            f"__PX_SCR_{PLACEHOLDER_SALT}_{idx}__", open_tag + body + close_tag, 1
        )

    for idx, (open_tag, body, close_tag) in enumerate(styles):
        if body.strip():
            body = rewrite_css(body, current_prefix, real_url)
        html_text = html_text.replace(
            f"__PX_STY_{PLACEHOLDER_SALT}_{idx}__", open_tag + body + close_tag, 1
        )

    guard = build_frame_guard_script(current_prefix, real_origin, real_url)
    if "<head" in html_text.lower():
        html_text = re.sub(r"(<head[^>]*>)", r"\1" + guard, html_text, count=1, flags=re.IGNORECASE)
    else:
        html_text = guard + html_text

    return html_text


@app.before_request
def check_pin_auth():
    if not PROXY_PIN or request.path in ("/proxy-auth", "/proxy-health"):
        return None
    if request.cookies.get("proxy_pin") == PROXY_PIN:
        return None
    if request.path.startswith("/proxy-ai"):
        return jsonify({"error": "غير مصرح"}), 401
    return redirect(f"/proxy-auth?next={quote(request.full_path, safe='')}")


@app.route("/proxy-health")
def proxy_health():
    return jsonify({"ok": True}), 200


@app.route("/proxy-auth", methods=["GET", "POST"])
def proxy_auth():
    if not PROXY_PIN:
        return redirect("/proxy-home")
    err = ""
    if request.method == "POST":
        pin = (request.form.get("pin") or "").strip()
        if pin == PROXY_PIN:
            nxt = request.args.get("next") or "/proxy-home"
            if not nxt.startswith("/"):
                nxt = "/proxy-home"
            resp = redirect(nxt)
            resp.set_cookie("proxy_pin", PROXY_PIN, path="/", httponly=True, samesite="Lax")
            return resp
        err = "<p style='color:#dc2626;'>الرمز غير صحيح</p>"
    return f"""<!DOCTYPE html><html lang="ar" dir="rtl"><head><meta charset="utf-8">
    <meta name="viewport" content="width=device-width,initial-scale=1"><title>تسجيل الدخول</title></head>
    <body style="font-family:sans-serif;max-width:360px;margin:60px auto;padding:20px;">
    <h3>أدخل رمز البروكسي</h3>{err}
    <form method="post"><input type="password" name="pin" placeholder="PIN" required
    style="width:100%;padding:10px;margin:10px 0;box-sizing:border-box;">
    <button type="submit" style="width:100%;padding:10px;background:#1a73e8;color:#fff;border:none;border-radius:6px;">دخول</button></form>
    </body></html>"""


def _detect_image_mime(raw_bytes, header_ct=""):
    ct = (header_ct or "").split(";")[0].strip().lower()
    if ct in ("image/jpeg", "image/png", "image/webp", "image/heic", "image/heif"):
        return ct
    if raw_bytes.startswith(b"\x89PNG\r\n\x1a\n"):
        return "image/png"
    if raw_bytes.startswith(b"\xff\xd8\xff"):
        return "image/jpeg"
    if raw_bytes[:4] == b"RIFF" and raw_bytes[8:12] == b"WEBP":
        return "image/webp"
    return ""


def _fetch_fallback_images(image_urls, proxy_origin, sess):
    """Fetch any image URLs that failed browser-side canvas export concurrently."""
    if not image_urls:
        return []

    def fetch_one(item):
        if not isinstance(item, dict):
            return None
        raw_url = (item.get("url") or "").strip()
        label = (item.get("label") or "").strip()
        if not raw_url:
            return None

        target_url = raw_url
        if target_url.startswith(proxy_origin + "/p/"):
            target_url = target_url[len(proxy_origin):]
        target_url = normalize_url(target_url)
        if not is_safe_target(target_url):
            return None

        try:
            r = sess.get(target_url, timeout=3.5)
            if r.status_code != 200 or not r.content or len(r.content) > 2_000_000:
                return None
            mime = _detect_image_mime(r.content, r.headers.get("Content-Type", ""))
            if not mime:
                return None
            b64 = base64.b64encode(r.content).decode("ascii")
            return {"mime_type": mime, "data": b64, "label": label}
        except Exception:
            return None

    results = []
    with ThreadPoolExecutor(max_workers=4) as pool:
        for res in pool.map(fetch_one, image_urls[:4]):
            if res:
                results.append(res)
    return results


def _build_gemini_payload(parts, model_name, use_thinking_minimal=True):
    gen_cfg = {"maxOutputTokens": 700}
    if use_thinking_minimal and ("3.5" in model_name or "3.6" in model_name or "3.1" in model_name):
        gen_cfg["thinkingConfig"] = {"thinkingLevel": "MINIMAL"}
    return {
        "contents": [{"parts": parts}],
        "generationConfig": gen_cfg,
    }


def _candidate_models():
    models = [GEMINI_MODEL]
    for m in ("gemini-3.5-flash-lite", "gemini-3.6-flash", "gemini-2.5-flash-lite"):
        if m not in models:
            models.append(m)
    return models


@app.route("/proxy-ai", methods=["POST"])
def proxy_ai():
    data = request.get_json(silent=True) or {}
    question = (data.get("question") or "").strip()
    page_text = (data.get("page_text") or "")[:14000]
    page_url = data.get("page_url") or ""
    page_images = data.get("page_images") or []
    image_urls = data.get("image_urls") or []
    user_api_key = (data.get("api_key") or "").strip()

    if not question:
        return jsonify({"error": "يرجى كتابة سؤال."}), 400

    api_keys = get_ordered_gemini_keys(user_api_key)
    if not api_keys:
        return jsonify({"error": "يرجى إضافة مفتاح Gemini API في GEMINI_API_KEYS داخل الكود أو في متغيرات Railway أو حقل المفتاح."}), 400

    # تجميع الصور من المتصفح + جلب أي صور محجوبة عبر جلسة البروكسي عند الحاجة
    accepted_images = []
    for image_item in page_images[:6]:
        if not isinstance(image_item, dict):
            continue
        image_data = (image_item.get("data") or "").strip()
        mime_type = (image_item.get("mime_type") or "image/jpeg").strip().lower()
        if mime_type not in ("image/jpeg", "image/png", "image/webp", "image/heic", "image/heif"):
            continue
        if not image_data or len(image_data) > 2_000_000:
            continue
        accepted_images.append({
            "mime_type": mime_type,
            "data": image_data,
            "label": (image_item.get("label") or "").strip(),
        })

    if image_urls and len(accepted_images) < 6:
        proxy_origin, _ = get_proxy_origin()
        _, sess = get_client_session()
        fetched = _fetch_fallback_images(image_urls[: 6 - len(accepted_images)], proxy_origin, sess)
        accepted_images.extend(fetched)

    if not page_text.strip() and not accepted_images:
        return jsonify({"error": "لم أستطع قراءة نص أو صور من الصفحة المعروضة."}), 422

    prompt = (
        "أنت مساعد ذكي سريع لتحليل صفحات الأسئلة والاختبارات داخل متصفح.\n"
        "مهمتك الأساسية: اقرأ **كل الصور المرفقة** و**نص الصفحة** و**الاختيارات المرقمة**، ثم استخرج السؤال الحقيقي وأجب عليه بدقة واختصار.\n\n"
        "قواعد صارمة جداً:\n"
        "1) لا تكتفِ بطباعة ناتج الكود فقط! افهم نص السؤال نفسه (سواء كان في النص أو داخل صورة) وقارن الإجابة بالاختيارات الموجودة.\n"
        "2) افحص جميع الصور المرفقة بعناية فائقة (لقطات الشاشة، الكود المصوّر، الجداول، الرسومات، أو الاختيارات المصوّرة).\n"
        "3) حدد رقم الإجابة في الاختيارات بوضوح! إذا كانت الاختيارات مرقمة في الصفحة أو الصورة (1، 2، 3، 4 أو A، B، C، D أو أ، ب، ج، د) فاذكر الرقم/الرمز الصحيح ومحتواه. وإذا كانت غير مرقمة فاعتمد الترقيم الظاهر من قائمة الاختيارات (رقم 1، رقم 2، ...).\n"
        "4) التزم بهذا التنسيق المختصر والواضح لكل سؤال:\n"
        "• السؤال: [صياغة قصيرة جداً للسؤال]\n"
        "• الاختيارات: [عرض مختصر للاختيارات مرقمة إن وجدت]\n"
        "• الإجابة الصحيحة: الاختيار رقم (X) — [نص/محتوى الاختيار] (أو الإجابة المباشرة إذا لم توجد اختيارات)\n"
        "• السبب: [تفسير قصير جداً في سطر واحد]\n"
        "5) إذا لم يوجد أي سؤال واضح في النص أو الصور، قل: لم أجد سؤالاً واضحاً في الصفحة الحالية.\n"
        "6) أجب بالعربية وباختصار شديد لتظهر النتيجة بسرعة.\n\n"
        f"عدد الصور المرفقة: {len(accepted_images)}\n"
        f"رابط الصفحة: {page_url}\n"
        f"النص والاختيارات المستخرجة من الصفحة:\n{page_text}\n\n"
        f"المطلوب من المستخدم: {question}"
    )

    gemini_parts = [{"text": prompt}]
    for idx, img in enumerate(accepted_images, start=1):
        label_note = f" ({img['label']})" if img.get("label") else ""
        gemini_parts.append({"text": f"[صورة رقم {idx}{label_note}]"})
        gemini_parts.append({
            "inline_data": {
                "mime_type": img["mime_type"],
                "data": img["data"],
            }
        })

    models_to_try = _candidate_models()
    last_error = "تعذر الاتصال بـ Gemini."
    last_status = 502

    for key in api_keys:
        headers = {
            "Content-Type": "application/json",
            "x-goog-api-key": key,
        }
        for model_idx, model_name in enumerate(models_to_try):
            url = f"https://generativelanguage.googleapis.com/v1beta/models/{model_name}:generateContent"
            payload = _build_gemini_payload(gemini_parts, model_name, use_thinking_minimal=True)
            try:
                r = GEMINI_HTTP.post(url, headers=headers, json=payload, timeout=35)
                if r.status_code == 400 and "thinkingConfig" in payload.get("generationConfig", {}):
                    fallback_payload = _build_gemini_payload(gemini_parts, model_name, use_thinking_minimal=False)
                    r = GEMINI_HTTP.post(url, headers=headers, json=fallback_payload, timeout=35)

                if r.status_code == 200:
                    body = r.json()
                    candidates = body.get("candidates", [])
                    if candidates:
                        parts = candidates[0].get("content", {}).get("parts", [])
                        answer = "".join(p.get("text", "") for p in parts).strip()
                        if answer:
                            return jsonify({"answer": answer})
                    return jsonify({"answer": "لم يُرجع النموذج إجابة."})

                try:
                    err_msg = r.json().get("error", {}).get("message", r.text[:250])
                except Exception:
                    err_msg = r.text[:250]

                last_error = f"خطأ من Gemini ({r.status_code}): {err_msg}"
                last_status = 502

                # إذا كان الموديل غير متاح لهذا المفتاح، جرّب الموديل الاحتياطي؛ وإلا انتقل للمفتاح التالي
                if r.status_code == 404 and model_idx + 1 < len(models_to_try):
                    continue
                if r.status_code in (400, 401, 403, 404, 429, 500, 502, 503, 504):
                    break
                return jsonify({"error": last_error}), last_status
            except requests.RequestException as e:
                last_error = f"تعذر الاتصال بـ Gemini: {e}"
                last_status = 502
                break

    return jsonify({"error": last_error}), last_status


@app.route("/proxy-home")
def home():
    current = html.escape(request.cookies.get("proxy_last_url", "https://sprixportal.jp"), quote=True)
    return f"""<!DOCTYPE html>
<html lang="ar" dir="rtl">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width,initial-scale=1">
  <title>Web Proxy</title>
  <style>
    body {{ font-family: sans-serif; max-width: 500px; margin: 50px auto; padding: 16px; background: #f4f6f9; color: #222; }}
    .box {{ background: #fff; padding: 24px; border-radius: 12px; box-shadow: 0 2px 12px rgba(0,0,0,.08); }}
    h2 {{ margin-top: 0; }}
    input {{ width: 100%; box-sizing: border-box; padding: 12px; margin: 12px 0; border: 1px solid #ccc; border-radius: 8px; font-size: 16px; direction: ltr; }}
    button {{ width: 100%; padding: 12px; background: #1a73e8; color: #fff; border: none; border-radius: 8px; font-size: 16px; cursor: pointer; }}
    button:hover {{ background: #1558b0; }}
    .links {{ margin-top: 14px; font-size: 14px; }}
    .links a {{ color: #1a73e8; text-decoration: none; margin-left: 12px; }}
  </style>
</head>
<body>
  <div class="box">
    <h2>تشغيل موقع داخل إطار البروكسي (v4)</h2>
    <form action="/proxy-view" method="get">
      <input type="text" name="url" value="{current}" placeholder="https://example.com" required>
      <button type="submit">فتح داخل الإطار</button>
    </form>
    <div class="links">
      <a href="/proxy-view?url=https://sprixportal.jp">بوابة سبريكس (كيريو)</a>
      <a href="/proxy-reset">مسح جلسة تسجيل الدخول</a>
    </div>
  </div>
</body>
</html>"""


VIEW_FRAME_HTML = r"""<!DOCTYPE html>
<html lang="ar" dir="rtl">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width,initial-scale=1">
  <title>Proxy Frame v4</title>
  <style>
    * { box-sizing: border-box; }
    html, body { margin: 0; padding: 0; height: 100%; overflow: hidden; font-family: sans-serif; background: #eef1f5; }
    .app { display: flex; flex-direction: column; height: 100vh; }
    .topbar { display: flex; align-items: center; gap: 6px; padding: 8px 10px; background: #1e293b; color: #fff; flex-wrap: wrap; }
    .topbar form { display: flex; flex: 1; gap: 6px; min-width: 180px; }
    .topbar input { flex: 1; padding: 7px 10px; border-radius: 6px; border: none; font-size: 14px; direction: ltr; }
    .btn { padding: 7px 12px; border: none; border-radius: 6px; cursor: pointer; font-size: 13px; font-weight: bold; text-decoration: none; color: #fff; }
    .btn-go { background: #1a73e8; }
    .btn-ai { background: #10b981; }
    .btn-reset { background: #64748b; }
    .status { font-size: 12px; padding: 4px 10px; background: #0f172a; color: #86efac; display: flex; justify-content: space-between; align-items: center; }
    .status.escaped { background: #7f1d1d; color: #fecaca; }
    .main { display: flex; flex: 1; min-height: 0; position: relative; }
    iframe { flex: 1; width: 100%; height: 100%; border: 3px solid #1a73e8; background: #fff; }
    .sidebar { width: 330px; max-width: 90vw; background: #fff; border-right: 1px solid #cbd5e1; display: none; flex-direction: column; }
    .sidebar.open { display: flex; }
    .sb-head { padding: 10px 12px; background: #1a73e8; color: #fff; display: flex; justify-content: space-between; align-items: center; font-weight: bold; }
    .sb-key { padding: 8px 10px; background: #f8fafc; border-bottom: 1px solid #e2e8f0; display: flex; gap: 6px; }
    .sb-key input { flex: 1; padding: 6px 8px; border: 1px solid #cbd5e1; border-radius: 6px; font-size: 12px; direction: ltr; }
    .sb-key button { padding: 6px 10px; background: #16a34a; color: #fff; border: none; border-radius: 6px; font-size: 12px; cursor: pointer; }
    .sb-msgs { flex: 1; overflow-y: auto; padding: 10px; font-size: 14px; line-height: 1.6; }
    .sb-foot { padding: 8px; border-top: 1px solid #e2e8f0; display: flex; gap: 6px; }
    .sb-foot input { flex: 1; padding: 8px; border: 1px solid #cbd5e1; border-radius: 6px; font-size: 14px; }
    .sb-foot button { padding: 8px 12px; background: #1a73e8; color: #fff; border: none; border-radius: 6px; cursor: pointer; }

    .msg { position: relative; margin-bottom: 8px; padding: 8px 10px 8px 34px; border-radius: 8px; white-space: pre-wrap; word-break: break-word; }
    .msg.user { background: #e0f2fe; }
    .msg.bot { background: #f1f5f9; }
    .msg-del { position: absolute; top: 6px; left: 6px; width: 22px; height: 22px; border: 0; border-radius: 6px; background: rgba(15,23,42,.1); color: #334155; font-size: 13px; line-height: 1; cursor: pointer; display: flex; align-items: center; justify-content: center; }
    .msg-del:hover { background: #ef4444; color: #fff; }

    .page-ai-dock { position: fixed; left: 0; right: 0; bottom: 0; z-index: 90000; display: flex; justify-content: center; padding: 9px 12px calc(9px + env(safe-area-inset-bottom, 0px)); pointer-events: none; }
    .page-ai-btn { pointer-events: auto; width: min(560px, 100%); min-height: 48px; border: 0; border-radius: 14px; background: linear-gradient(135deg,#2563eb,#7c3aed); color: #fff; font-size: 15px; font-weight: 700; box-shadow: 0 5px 22px rgba(37,99,235,.32); cursor: pointer; }
    .page-ai-btn:disabled { opacity: .65; cursor: wait; }

    .page-ai-toast { position: fixed; left: 12px; right: 12px; bottom: 76px; z-index: 100000; max-width: 720px; margin: 0 auto; border-radius: 14px; background: #111827; color: #fff; box-shadow: 0 8px 30px rgba(0,0,0,.32); font-size: 14px; line-height: 1.65; direction: rtl; display: none; max-height: 48vh; overflow: hidden; flex-direction: column; }
    .page-ai-toast.show { display: flex; }
    .page-ai-toast.error { background: #7f1d1d; }
    .toast-head { display: flex; align-items: center; justify-content: space-between; gap: 8px; padding: 9px 14px; background: rgba(255,255,255,.07); border-bottom: 1px solid rgba(255,255,255,.12); flex: 0 0 auto; }
    .toast-title { font-size: 13px; font-weight: 700; color: #e2e8f0; }
    .toast-close { width: 28px; height: 28px; border: 0; border-radius: 8px; background: rgba(255,255,255,.15); color: #fff; font-size: 15px; font-weight: bold; cursor: pointer; display: flex; align-items: center; justify-content: center; flex: 0 0 auto; }
    .toast-close:hover { background: #ef4444; }
    .toast-body { padding: 12px 15px; white-space: pre-wrap; word-break: break-word; overflow-y: auto; -webkit-overflow-scrolling: touch; flex: 1 1 auto; }

    body { padding-bottom: 68px; }
    @media (max-width: 700px) { .page-ai-dock { padding-left: 12px; padding-right: 12px; } }

    /* إصلاح لوحة مساعد Gemini على شاشات الهواتف */
    @media (max-width: 700px) {
      .app { height: 100vh; height: 100dvh; }
      .main { position: relative; min-height: 0; overflow: hidden; }
      .sidebar,
      .sidebar.open {
        position: fixed;
        inset: 0;
        z-index: 99999;
        width: 100%;
        max-width: none;
        height: 100vh;
        height: 100dvh;
        min-height: 0;
        border: 0;
        display: none;
        flex-direction: column;
        background: #fff;
        overflow: hidden;
        padding-bottom: env(safe-area-inset-bottom, 0px);
      }
      .sidebar.open { display: flex; }
      .sb-head { flex: 0 0 auto; min-height: 48px; }
      .sb-key { flex: 0 0 auto; min-width: 0; }
      .sb-key input { min-width: 0; width: 0; font-size: 16px; }
      .sb-msgs {
        display: block;
        flex: 1 1 auto;
        min-height: 0;
        overflow-y: auto;
        -webkit-overflow-scrolling: touch;
      }
      .sb-foot {
        display: flex;
        flex: 0 0 auto;
        width: 100%;
        min-width: 0;
        padding: 10px;
        padding-bottom: max(10px, env(safe-area-inset-bottom, 0px));
        background: #fff;
        position: relative;
        z-index: 2;
      }
      .sb-foot input {
        display: block;
        flex: 1 1 0;
        width: 0;
        min-width: 0;
        height: 44px;
        font-size: 16px;
        direction: rtl;
        -webkit-appearance: none;
      }
      .sb-foot button {
        display: block;
        flex: 0 0 auto;
        min-width: 64px;
        min-height: 44px;
        white-space: nowrap;
      }
    }
  </style>
</head>
<body>
<div class="app">
  <div class="topbar">
    <form action="/proxy-view" method="get">
      <input id="urlInput" type="text" name="url" value="__SAFE_RAW_URL__" placeholder="https://example.com" required>
      <button class="btn btn-go" type="submit">فتح</button>
    </form>
    <button class="btn btn-ai" type="button" onclick="toggleAi()">مساعد AI</button>
    <a class="btn btn-reset" href="/proxy-reset">مسح الجلسة</a>
  </div>
  <div id="statusBar" class="status">
    <span id="statusText">داخل إطار البروكسي (v4)</span>
    <span id="pathText" style="direction:ltr;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;max-width:60%;"></span>
  </div>
  <div class="main">
    <div id="sidebar" class="sidebar">
      <div class="sb-head">
        <span>مساعد الصفحة (Gemini)</span>
        <button type="button" onclick="toggleAi()" style="background:none;border:none;color:#fff;font-size:18px;cursor:pointer;">✕</button>
      </div>
      <div class="sb-key">
        <input id="apiKey" type="password" placeholder="__KEY_PLACEHOLDER__">
        <button id="saveKeyBtn" type="button" onclick="saveKey()">حفظ</button>
      </div>
      <div id="msgs" class="sb-msgs">
        <div style="color:#64748b;font-size:13px;">اسألني عن الصفحة المعروضة في الإطار.</div>
      </div>
      <div class="sb-foot">
        <input id="qInput" type="text" placeholder="اكتب سؤالك عن الصفحة...">
        <button id="askBtn" type="button" onclick="askAi()">إرسال</button>
      </div>
    </div>
    <iframe id="pxFrame" src="/go?url=__ENCODED_URL__" sandbox="allow-forms allow-scripts allow-same-origin allow-popups allow-modals allow-downloads"></iframe>
  </div>
</div>
<div id="pageAiToast" class="page-ai-toast" role="status" aria-live="polite">
  <div class="toast-head">
    <span class="toast-title">إجابة الذكاء الاصطناعي</span>
    <button id="pageAiToastClose" class="toast-close" type="button" onclick="hidePageAiToast()" aria-label="حذف الرسالة" title="حذف الإجابة">✕</button>
  </div>
  <div id="pageAiToastBody" class="toast-body"></div>
</div>
<div class="page-ai-dock"><button id="pageAiBtn" class="page-ai-btn" type="button" onclick="analyzeCurrentPage()">✨ حلّل الصفحة وأجب عن أسئلتها بالذكاء الاصطناعي</button></div>

<script>
  var frame = document.getElementById('pxFrame');
  var statusBar = document.getElementById('statusBar');
  var statusText = document.getElementById('statusText');
  var pathText = document.getElementById('pathText');
  var sidebar = document.getElementById('sidebar');
  var apiKeyInput = document.getElementById('apiKey');
  var saveKeyBtn = document.getElementById('saveKeyBtn');
  var msgs = document.getElementById('msgs');
  var qInput = document.getElementById('qInput');
  var askBtn = document.getElementById('askBtn');
  var pageAiBtn = document.getElementById('pageAiBtn');
  var pageAiToast = document.getElementById('pageAiToast');
  var pageAiToastBody = document.getElementById('pageAiToastBody');
  var pageAiToastTimer = null;
  var busy = false;

  try {
    var saved = localStorage.getItem('_px_gemini_key') || '';
    if (saved) apiKeyInput.value = saved;
  } catch (e) {}

  function saveKey() {
    try { localStorage.setItem('_px_gemini_key', apiKeyInput.value.trim()); } catch (e) {}
    saveKeyBtn.textContent = 'تم';
    setTimeout(function() { saveKeyBtn.textContent = 'حفظ'; }, 1200);
  }

  function toggleAi() { sidebar.classList.toggle('open'); }

  frame.addEventListener('load', function() {
    try {
      var p = frame.contentWindow.location.pathname;
      if (p === '/proxy-home' || p === '/proxy-auth') {
        statusBar.classList.add('escaped');
        statusText.textContent = 'تنبيه: تم توجيه الإطار لصفحة البروكسي';
        pathText.textContent = p;
      } else {
        statusBar.classList.remove('escaped');
        statusText.textContent = 'داخل إطار البروكسي (v4)';
        var realUrl = frame.contentWindow._pxRealUrl || '';
        pathText.textContent = realUrl || p.replace(/^\/p\/(https?)\//, '$1://');
      }
    } catch (e) {
      statusBar.classList.add('escaped');
      statusText.textContent = 'تنبيه: الصفحة خرجت من نطاق البروكسي!';
      pathText.textContent = '';
    }
  });

  function addMsg(cls, sender, text) {
    var d = document.createElement('div');
    d.className = 'msg ' + cls;

    var delBtn = document.createElement('button');
    delBtn.className = 'msg-del';
    delBtn.type = 'button';
    delBtn.title = 'حذف الرسالة';
    delBtn.setAttribute('aria-label', 'حذف الرسالة');
    delBtn.textContent = '✕';
    delBtn.onclick = function() { d.remove(); };

    var span = document.createElement('span');
    span.className = 'msg-text';
    span.textContent = sender + ': ' + text;

    d.appendChild(delBtn);
    d.appendChild(span);
    d._textEl = span;

    msgs.appendChild(d);
    msgs.scrollTop = msgs.scrollHeight;
    return d;
  }

  function hidePageAiToast() {
    if (pageAiToastTimer) {
      clearTimeout(pageAiToastTimer);
      pageAiToastTimer = null;
    }
    pageAiToast.classList.remove('show', 'error');
    pageAiToastBody.textContent = '';
  }

  function showPageAiToast(message, isError, autoHideMs) {
    pageAiToastBody.textContent = message;
    pageAiToast.classList.toggle('error', !!isError);
    pageAiToast.classList.add('show');
    if (pageAiToastTimer) {
      clearTimeout(pageAiToastTimer);
      pageAiToastTimer = null;
    }
    if (autoHideMs && autoHideMs > 0) {
      pageAiToastTimer = setTimeout(hidePageAiToast, autoHideMs);
    }
  }

  function collectAccessibleDocs(rootDoc) {
    var docs = [];
    var seen = new Set();
    function walk(d, depth) {
      if (!d || seen.has(d) || depth > 3 || docs.length >= 10) return;
      seen.add(d);
      docs.push(d);
      try {
        var iframes = d.querySelectorAll('iframe');
        for (var i = 0; i < iframes.length && docs.length < 10; i++) {
          try {
            var nd = iframes[i].contentDocument || (iframes[i].contentWindow && iframes[i].contentWindow.document);
            if (nd && nd.body) walk(nd, depth + 1);
          } catch (e) {}
        }
      } catch (e) {}
    }
    walk(rootDoc, 0);
    return docs;
  }

  function isElementVisible(el) {
    if (!el || !el.getBoundingClientRect) return false;
    var r = el.getBoundingClientRect();
    if (r.width <= 0 || r.height <= 0) return false;
    try {
      var st = (el.ownerDocument.defaultView || window).getComputedStyle(el);
      if (st.display === 'none' || st.visibility === 'hidden' || st.opacity === '0') return false;
    } catch (e) {}
    return true;
  }

  function getOptionLabelText(el, doc) {
    var txt = '';
    try {
      if (el.labels && el.labels.length) {
        txt = Array.prototype.map.call(el.labels, function(l) { return (l.innerText || l.textContent || '').trim(); }).join(' ');
      }
      if (!txt && el.id) {
        var lbl = doc.querySelector('label[for="' + CSS.escape(el.id) + '"]');
        if (lbl) txt = (lbl.innerText || lbl.textContent || '').trim();
      }
      if (!txt) {
        var parentLbl = el.closest('label, [role="radio"], [role="option"], [role="checkbox"], li, .option, .choice, .answer');
        if (parentLbl) txt = (parentLbl.innerText || parentLbl.textContent || '').trim();
      }
      if (!txt && el.parentElement) {
        txt = (el.parentElement.innerText || el.parentElement.textContent || '').trim();
      }
      if (!txt) {
        txt = el.getAttribute('aria-label') || el.getAttribute('title') || '';
      }
    } catch (e) {}
    return (txt || '').replace(/\s+/g, ' ').trim();
  }

  function extractStructuredChoices(docs) {
    var choices = [];
    var seenText = new Set();

    function pushChoice(txt, hasImg, selected) {
      var clean = (txt || '').replace(/\s+/g, ' ').trim();
      if (!clean && !hasImg) return;
      if (clean.length > 260) clean = clean.slice(0, 260) + '...';
      var key = clean + (hasImg ? '|IMG' : '');
      if (seenText.has(key)) return;
      seenText.add(key);
      choices.push({
        num: choices.length + 1,
        text: clean || '[اختيار مصوّر]',
        hasImg: !!hasImg,
        selected: !!selected
      });
    }

    for (var dIdx = 0; dIdx < docs.length; dIdx++) {
      var doc = docs[dIdx];
      if (!doc || !doc.body) continue;

      var inputs = doc.querySelectorAll('input[type="radio"], input[type="checkbox"]');
      for (var i = 0; i < inputs.length && choices.length < 24; i++) {
        var inp = inputs[i];
        var container = inp.closest('label, li, div, span') || inp.parentElement;
        var hasImg = !!(container && container.querySelector && container.querySelector('img, svg, canvas'));
        var labelTxt = getOptionLabelText(inp, doc);
        pushChoice(labelTxt, hasImg, inp.checked);
      }

      var ariaOpts = doc.querySelectorAll('[role="radio"], [role="option"], [role="checkbox"]');
      for (var j = 0; j < ariaOpts.length && choices.length < 24; j++) {
        var opt = ariaOpts[j];
        if (!isElementVisible(opt)) continue;
        var optImg = !!(opt.querySelector && opt.querySelector('img, svg, canvas'));
        var optTxt = (opt.innerText || opt.textContent || opt.getAttribute('aria-label') || '').trim();
        var checked = opt.getAttribute('aria-checked') === 'true' || opt.getAttribute('aria-selected') === 'true';
        pushChoice(optTxt, optImg, checked);
      }

      if (choices.length === 0) {
        var optContainers = doc.querySelectorAll('[class*="choice"], [class*="option"], [class*="answer"], [data-testid*="choice"], [data-testid*="option"]');
        for (var k = 0; k < optContainers.length && choices.length < 24; k++) {
          var card = optContainers[k];
          if (!isElementVisible(card)) continue;
          if (card.querySelectorAll('[class*="choice"], [class*="option"], [class*="answer"]').length > 1) continue;
          var cTxt = (card.innerText || card.textContent || '').trim();
          var cImg = !!(card.querySelector && card.querySelector('img, svg, canvas'));
          if ((cTxt && cTxt.length <= 200) || cImg) {
            pushChoice(cTxt, cImg, false);
          }
        }
      }
    }

    if (!choices.length) return '';
    return '\n\n=== الاختيارات الظاهرة في الصفحة (مرقمة بالترتيب) ===\n' +
      choices.map(function(c) {
        var tags = [];
        if (c.hasImg) tags.push('يحتوي صورة');
        if (c.selected) tags.push('محدد حالياً');
        var suffix = tags.length ? ' (' + tags.join('، ') + ')' : '';
        return 'اختيار ' + c.num + ': ' + c.text + suffix;
      }).join('\n');
  }

  function readProxiedPage() {
    var doc = frame.contentDocument || (frame.contentWindow && frame.contentWindow.document);
    if (!doc || !doc.body) throw new Error('الصفحة لم تكتمل بعد. انتظر تحميلها ثم اضغط مرة أخرى.');

    var docs = collectAccessibleDocs(doc);
    var chunks = [];

    for (var dIdx = 0; dIdx < docs.length; dIdx++) {
      var d = docs[dIdx];
      if (!d || !d.body) continue;
      var bodyText = (d.body.innerText || d.body.textContent || '').trim();
      if (bodyText) chunks.push(bodyText);

      var nodes = d.querySelectorAll('input:not([type="radio"]):not([type="checkbox"]):not([type="hidden"]), textarea, select, img[alt], [aria-label], [title]');
      for (var i = 0; i < nodes.length && i < 180; i++) {
        var el = nodes[i], tag = (el.tagName || '').toLowerCase(), value = '';
        if (tag === 'input' || tag === 'textarea') value = el.value || el.placeholder || '';
        else if (tag === 'select') value = el.options && el.selectedIndex >= 0 ? el.options[el.selectedIndex].text : '';
        else value = el.getAttribute('alt') || el.getAttribute('aria-label') || el.getAttribute('title') || '';
        if (value && value.trim()) chunks.push(value.trim());
      }
    }

    var choicesText = extractStructuredChoices(docs);
    var text = chunks.join('\n').replace(/\n{3,}/g, '\n\n').trim() + choicesText;

    return {
      text: text.slice(0, 20000),
      url: (frame.contentWindow && frame.contentWindow._pxRealUrl) || frame.src || '',
      docs: docs
    };
  }

  function getImageContextLabel(el) {
    try {
      var alt = (el.getAttribute && (el.getAttribute('alt') || el.getAttribute('aria-label') || el.getAttribute('title'))) || '';
      var parentChoice = el.closest && el.closest('label, [role="radio"], [role="option"], [role="checkbox"], [class*="choice"], [class*="option"], [class*="answer"], li');
      var nearText = parentChoice ? (parentChoice.innerText || parentChoice.textContent || '').replace(/\s+/g, ' ').trim().slice(0, 80) : '';
      if (alt && nearText) return alt + ' - ' + nearText;
      return alt || nearText || '';
    } catch (e) {
      return '';
    }
  }

  function encodeCanvasJpeg(sourceEl, w, h, maxSide, quality) {
    var scale = Math.min(1, maxSide / Math.max(w, h));
    var canvas = document.createElement('canvas');
    canvas.width = Math.max(1, Math.round(w * scale));
    canvas.height = Math.max(1, Math.round(h * scale));
    var ctx = canvas.getContext('2d');
    ctx.fillStyle = '#ffffff';
    ctx.fillRect(0, 0, canvas.width, canvas.height);
    ctx.drawImage(sourceEl, 0, 0, canvas.width, canvas.height);
    var dataUrl = canvas.toDataURL('image/jpeg', quality);
    return dataUrl.split(',')[1] || '';
  }

  function extractPageImages(docs) {
    return new Promise(async function(resolve) {
      var results = [];
      var fallbackUrls = [];
      var seenSrc = new Set();
      var MAX_IMAGES = 6;
      var MAX_SIDE = 1024;
      var QUALITY = 0.72;

      var allImgs = [];
      var allCanvases = [];
      var allSvgs = [];
      var bgCandidates = [];

      for (var dIdx = 0; dIdx < docs.length; dIdx++) {
        var doc = docs[dIdx];
        if (!doc || !doc.body) continue;

        var imgs = Array.prototype.slice.call(doc.querySelectorAll('img'));
        imgs.forEach(function(img) { allImgs.push(img); });

        var canvases = Array.prototype.slice.call(doc.querySelectorAll('canvas'));
        canvases.forEach(function(cv) { allCanvases.push(cv); });

        var svgs = Array.prototype.slice.call(doc.querySelectorAll('svg'));
        svgs.forEach(function(sv) { allSvgs.push(sv); });

        var styled = doc.querySelectorAll('[style*="background"]');
        for (var sIdx = 0; sIdx < styled.length && bgCandidates.length < 6; sIdx++) {
          bgCandidates.push(styled[sIdx]);
        }
      }

      var candidateImgs = allImgs.filter(function(img) {
        var rect = img.getBoundingClientRect();
        if (img.complete && img.naturalWidth > 0) {
          return img.naturalWidth >= 40 && img.naturalHeight >= 30;
        }
        return rect.width >= 35 && rect.height >= 30;
      }).slice(0, 10);

      await Promise.all(candidateImgs.map(function(img) {
        if (img.complete && img.naturalWidth > 0) return Promise.resolve();
        return new Promise(function(done) {
          var timer = setTimeout(done, 700);
          img.addEventListener('load', function() { clearTimeout(timer); done(); }, { once: true });
          img.addEventListener('error', function() { clearTimeout(timer); done(); }, { once: true });
        });
      }));

      for (var i = 0; i < candidateImgs.length && results.length < MAX_IMAGES; i++) {
        var img = candidateImgs[i];
        var srcKey = img.currentSrc || img.src || '';
        if (srcKey && seenSrc.has(srcKey)) continue;
        if (srcKey) seenSrc.add(srcKey);
        var label = getImageContextLabel(img);

        if (!img.naturalWidth || !img.naturalHeight || img.naturalWidth < 40 || img.naturalHeight < 30) {
          if (srcKey && /^https?:\/\//i.test(srcKey) && fallbackUrls.length < 4) {
            fallbackUrls.push({ url: srcKey, label: label });
          }
          continue;
        }

        try {
          var base64 = encodeCanvasJpeg(img, img.naturalWidth, img.naturalHeight, MAX_SIDE, QUALITY);
          if (base64 && base64.length <= 1600000) {
            results.push({ mime_type: 'image/jpeg', data: base64, label: label });
          }
        } catch (e) {
          if (srcKey && fallbackUrls.length < 4) {
            fallbackUrls.push({ url: srcKey, label: label });
          }
        }
      }

      for (var c = 0; c < allCanvases.length && results.length < MAX_IMAGES; c++) {
        try {
          var cv = allCanvases[c];
          if (!isElementVisible(cv)) continue;
          if (cv.width < 80 || cv.height < 40) continue;
          var cvB64 = encodeCanvasJpeg(cv, cv.width, cv.height, MAX_SIDE, QUALITY);
          if (cvB64 && cvB64.length <= 1600000) {
            results.push({ mime_type: 'image/jpeg', data: cvB64, label: getImageContextLabel(cv) || 'رسم توضيحي / Canvas' });
          }
        } catch (e) {}
      }

      for (var v = 0; v < allSvgs.length && results.length < MAX_IMAGES; v++) {
        try {
          var sv = allSvgs[v];
          if (!isElementVisible(sv)) continue;
          var r = sv.getBoundingClientRect();
          if (r.width < 85 || r.height < 45) continue;
          var xml = new XMLSerializer().serializeToString(sv);
          var blob = new Blob([xml], { type: 'image/svg+xml;charset=utf-8' });
          var blobUrl = URL.createObjectURL(blob);
          await new Promise(function(done) {
            var tmp = new Image();
            var t = setTimeout(function() { URL.revokeObjectURL(blobUrl); done(); }, 500);
            tmp.onload = function() {
              clearTimeout(t);
              try {
                var svgB64 = encodeCanvasJpeg(tmp, r.width, r.height, MAX_SIDE, QUALITY);
                if (svgB64 && svgB64.length <= 1600000) {
                  results.push({ mime_type: 'image/jpeg', data: svgB64, label: getImageContextLabel(sv) || 'رسم SVG' });
                }
              } catch (err) {}
              URL.revokeObjectURL(blobUrl);
              done();
            };
            tmp.onerror = function() { clearTimeout(t); URL.revokeObjectURL(blobUrl); done(); };
            tmp.src = blobUrl;
          });
        } catch (e) {}
      }

      for (var b = 0; b < bgCandidates.length && (results.length + fallbackUrls.length) < MAX_IMAGES; b++) {
        try {
          var el = bgCandidates[b];
          if (!isElementVisible(el)) continue;
          var br = el.getBoundingClientRect();
          if (br.width < 70 || br.height < 40) continue;
          var bg = (el.ownerDocument.defaultView || window).getComputedStyle(el).backgroundImage || '';
          var m = bg.match(/url\(["']?([^"')]+)["']?\)/i);
          if (m && m[1] && !seenSrc.has(m[1]) && !m[1].startsWith('data:image/svg')) {
            seenSrc.add(m[1]);
            fallbackUrls.push({ url: m[1], label: getImageContextLabel(el) });
          }
        } catch (e) {}
      }

      resolve({ images: results, imageUrls: fallbackUrls });
    });
  }

  function analyzeCurrentPage() {
    if (busy) return;
    var page;
    try {
      page = readProxiedPage();
    } catch (e) {
      showPageAiToast(e.message || 'تعذرت قراءة الصفحة الحالية.', true, 12000);
      return;
    }

    var key = (apiKeyInput && apiKeyInput.value || '').trim();
    try { if (key) localStorage.setItem('_px_gemini_key', key); } catch (e) {}

    busy = true;
    pageAiBtn.disabled = true;
    pageAiBtn.textContent = '⏳ جاري التحليل...';
    showPageAiToast('جاري قراءة السؤال والاختيارات والصور...', false, 0);

    extractPageImages(page.docs).then(function(media) {
      showPageAiToast('تم تجهيز ' + media.images.length + ' صورة. جاري استخراج الإجابة...', false, 0);
      return fetch('/proxy-ai', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          question: 'اقرأ الصور ونص الصفحة، حدد السؤال والاختيارات المرقمة، ثم أجب باختصار مع ذكر رقم الإجابة في الاختيارات.',
          page_text: page.text,
          page_images: media.images,
          image_urls: media.imageUrls,
          page_url: page.url,
          api_key: key
        })
      });
    })
    .then(function(r) {
      return r.json().then(function(data) {
        if (!r.ok) throw new Error(data.error || ('خطأ HTTP ' + r.status));
        return data;
      });
    })
    .then(function(data) {
      showPageAiToast(data.answer || 'لم يصل رد من Gemini.', false, 0);
    })
    .catch(function(err) {
      showPageAiToast(err.message || 'تعذر الاتصال بخدمة الذكاء الاصطناعي.', true, 14000);
    })
    .finally(function() {
      busy = false;
      pageAiBtn.disabled = false;
      pageAiBtn.textContent = '✨ حلّل الصفحة وأجب عن أسئلتها بالذكاء الاصطناعي';
    });
  }

  function askAi() {
    if (busy) return;
    var q = qInput.value.trim(), key = apiKeyInput.value.trim();
    if (!q) return;
    try { if (key) localStorage.setItem('_px_gemini_key', key); } catch (e) {}
    var page = { text: '', url: '', docs: [] };
    try { page = readProxiedPage(); } catch (e) {}

    busy = true;
    askBtn.disabled = true;
    qInput.value = '';
    addMsg('user', 'أنت', q);
    var loading = addMsg('bot', 'المساعد', 'جاري قراءة الصفحة والصور...');

    var mediaPromise = page.docs && page.docs.length
      ? extractPageImages(page.docs)
      : Promise.resolve({ images: [], imageUrls: [] });

    mediaPromise.then(function(media) {
      return fetch('/proxy-ai', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          question: q,
          page_text: page.text,
          page_images: media.images,
          image_urls: media.imageUrls,
          page_url: page.url,
          api_key: key
        })
      });
    })
    .then(function(r) {
      return r.json().then(function(data) {
        if (!r.ok) throw new Error(data.error || 'فشل الطلب');
        return data;
      });
    })
    .then(function(data) {
      loading._textEl.textContent = 'المساعد: ' + (data.answer || 'لا توجد إجابة');
    })
    .catch(function(err) {
      loading._textEl.textContent = 'المساعد: ' + (err.message || 'تعذر الاتصال بالخادم.');
    })
    .finally(function() {
      busy = false;
      askBtn.disabled = false;
    });
  }

  qInput.addEventListener('keydown', function(e) {
    if (e.key === 'Enter') askAi();
  });
</script>
</body>
</html>"""


@app.route("/proxy-view")
def view_frame():
    raw_url = normalize_url(request.args.get("url") or request.cookies.get("proxy_last_url") or "https://sprixportal.jp")
    safe_raw_url = html.escape(raw_url, quote=True)
    encoded = quote(raw_url, safe="")
    has_code_keys = bool(get_ordered_gemini_keys(""))
    key_placeholder = (
        "تمت إضافة مفاتيح في السيرفر (اختياري هنا)"
        if has_code_keys
        else "مفتاح Gemini API (أو أضفه في GEMINI_API_KEYS بالكود)"
    )
    return (
        VIEW_FRAME_HTML
        .replace("__SAFE_RAW_URL__", safe_raw_url)
        .replace("__ENCODED_URL__", encoded)
        .replace("__KEY_PLACEHOLDER__", html.escape(key_placeholder, quote=True))
    )


@app.route("/proxy-reset")
def reset_session():
    sid = request.cookies.get("proxy_sid")
    if sid:
        with SESSIONS_LOCK:
            if sid in SESSIONS:
                SESSIONS[sid]["session"].close()
                del SESSIONS[sid]
    resp = redirect("/proxy-home")
    resp.delete_cookie("proxy_sid")
    resp.delete_cookie("proxy_last_base")
    resp.delete_cookie("proxy_last_url")
    return resp


@app.route("/go")
def go():
    url = normalize_url(request.args.get("url", ""))
    if not url or not is_safe_target(url):
        return redirect("/proxy-home")
    sid, _ = get_client_session()
    resp = redirect(to_proxy_path(url))
    resp.set_cookie("proxy_sid", sid, path="/", samesite="Lax")
    resp.set_cookie("proxy_last_url", url, path="/", samesite="Lax")
    return resp


def handle_proxy_request(scheme, netloc, path):
    if scheme not in ("http", "https"):
        return Response("Invalid scheme", status=400)

    proxy_origin, proxy_host = get_proxy_origin()
    target_base = f"{scheme}://{netloc}"
    target_url = f"{target_base}/{path}" if path else f"{target_base}/"

    qs = request.query_string.decode("utf-8", errors="ignore")
    if qs:
        qs = unrewrite_inbound(qs, proxy_origin)
        target_url += f"?{qs}"

    if not is_safe_target(target_url):
        return Response("Forbidden Target", status=403)

    sid, sess = get_client_session()

    headers = {}
    for k, v in request.headers:
        kl = k.lower()
        if kl in {"host", "content-length", "cookie", "accept-encoding"} or kl.startswith(("sec-fetch-", "x-forwarded-")):
            continue
        if kl == "origin":
            headers[k] = target_base
        elif kl == "referer":
            m = re.search(r"/p/(https?)/([^/?#]+)(/[^#]*)?", v)
            if m:
                headers[k] = f"{m.group(1)}://{m.group(2)}{m.group(3) or '/'}"
            else:
                parsed_ref = urlparse(v)
                if parsed_ref.path in ("/proxy-view", "/proxy-home"):
                    headers[k] = target_base + "/"
                else:
                    ref_path = parsed_ref.path or "/"
                    if parsed_ref.query:
                        ref_path += f"?{parsed_ref.query}"
                    headers[k] = target_base + ref_path
        else:
            headers[k] = v

    headers["Accept-Encoding"] = "gzip, deflate"

    raw_body = request.get_data()
    req_ct = (request.content_type or "").lower()
    if raw_body and any(t in req_ct for t in ("application/json", "application/x-www-form-urlencoded", "text/")):
        try:
            body_str = raw_body.decode("utf-8")
            body_str = unrewrite_inbound(body_str, proxy_origin)
            raw_body = body_str.encode("utf-8")
        except Exception:
            pass

    try:
        resp = sess.request(
            method=request.method,
            url=target_url,
            headers=headers,
            data=raw_body,
            allow_redirects=False,
            stream=True,
            timeout=30,
        )
    except requests.RequestException as e:
        return Response(f"Proxy Error: {e}", status=502)

    response_headers = []
    for k, v in resp.headers.items():
        kl = k.lower()
        if kl in HOP_BY_HOP_HEADERS or kl == "set-cookie":
            continue
        if kl == "location":
            abs_loc = urljoin(target_url, v)
            if abs_loc.startswith(("http://", "https://")):
                v = to_proxy_path(abs_loc)
        response_headers.append((k, v))

    content_type = resp.headers.get("Content-Type", "").lower()
    is_html = "text/html" in content_type
    is_js = "javascript" in content_type or path.lower().endswith((".js", ".mjs"))
    is_css = "text/css" in content_type or path.lower().endswith(".css")
    is_json = "application/json" in content_type

    if (is_html or is_js or is_css or is_json) and resp.status_code not in (204, 304):
        raw_bytes = resp.content
        resp.close()
        encoding = resp.encoding
        if not encoding or encoding.lower() == "iso-8859-1":
            encoding = resp.apparent_encoding or "utf-8"
        text = raw_bytes.decode(encoding, errors="replace")

        if is_html:
            text = rewrite_html(text, scheme, netloc, target_url, proxy_origin, proxy_host)
            ct = "text/html; charset=utf-8"
        elif is_js:
            text = rewrite_js(text, proxy_origin, proxy_host)
            ct = "application/javascript; charset=utf-8"
        elif is_json:
            text = rewrite_urls_in_text(text, proxy_origin, proxy_host)
            ct = "application/json; charset=utf-8"
        else:
            text = rewrite_css(text, f"/p/{scheme}/{netloc}", target_url)
            ct = "text/css; charset=utf-8"

        response_headers = [(k, ct if k.lower() == "content-type" else v) for k, v in response_headers]
        out = Response(text.encode("utf-8"), status=resp.status_code, headers=response_headers)
    else:
        def generate():
            try:
                for chunk in resp.iter_content(chunk_size=65536):
                    if chunk:
                        yield chunk
            finally:
                resp.close()

        out = Response(
            stream_with_context(generate()),
            status=resp.status_code,
            headers=response_headers,
        )

    for c in resp.cookies:
        if not c.has_nonstandard_attr("HttpOnly"):
            out.set_cookie(c.name, c.value or "", path="/", samesite="Lax")

    out.set_cookie("proxy_sid", sid, path="/", samesite="Lax")
    if is_html:
        out.set_cookie("proxy_last_base", f"/p/{scheme}/{netloc}", path="/", samesite="Lax")
    return out


@app.route("/p/<scheme>/<netloc>", defaults={"path": ""}, methods=["GET", "POST", "PUT", "DELETE", "PATCH", "OPTIONS"])
@app.route("/p/<scheme>/<netloc>/", defaults={"path": ""}, methods=["GET", "POST", "PUT", "DELETE", "PATCH", "OPTIONS"])
@app.route("/p/<scheme>/<netloc>/<path:path>", methods=["GET", "POST", "PUT", "DELETE", "PATCH", "OPTIONS"])
def proxy_path(scheme, netloc, path):
    return handle_proxy_request(scheme, netloc, path)


@app.route("/", defaults={"path": ""}, methods=["GET", "POST", "PUT", "DELETE", "PATCH", "OPTIONS"])
@app.route("/<path:path>", methods=["GET", "POST", "PUT", "DELETE", "PATCH", "OPTIONS"])
def fallback_root(path):
    """التقاط أي طلب نسبي أو تنقل SPA وتمريره مباشرة للنطاق النشط"""
    if path.startswith(("p/http/", "p/https/", "proxy-")):
        return Response("Not Found", status=404)

    ref = request.headers.get("Referer", "")
    m = re.search(r"/p/(https?)/([^/?#]+)", ref)
    if m:
        scheme, netloc = m.group(1), m.group(2)
    else:
        base_prefix = request.cookies.get("proxy_last_base", "")
        m2 = re.match(r"^/p/(https?)/([^/?#]+)$", base_prefix)
        if not m2:
            return redirect("/proxy-home")
        scheme, netloc = m2.group(1), m2.group(2)

    if not path:
        is_iframe = request.headers.get("Sec-Fetch-Dest", "").lower() == "iframe"
        if not is_iframe and not m:
            return redirect("/proxy-home")

    return handle_proxy_request(scheme, netloc, path)


if __name__ == "__main__":
    ips = get_local_ips()
    tunnel = None

    print("=" * 54)
    print("Path-Based Web Proxy v4 + Side AI is running!")
    print(f"On this phone:    http://127.0.0.1:{PORT}/proxy-home")
    for ip in ips:
        print(f"On other devices on the same Wi-Fi: http://{ip}:{PORT}/proxy-home")

    # Start a public HTTPS tunnel when pyngrok and an account token are available.
    ngrok_token = (os.environ.get("NGROK_AUTHTOKEN") or "").strip()
    if ngrok is not None:
        if not ngrok_token:
            try:
                ngrok_token = input("Paste your ngrok Authtoken (Enter to skip public link): ").strip()
            except EOFError:
                ngrok_token = ""

        if ngrok_token:
            try:
                ngrok.set_auth_token(ngrok_token)
                tunnel = ngrok.connect(PORT, "http", bind_tls=True)
                public_url = tunnel.public_url
                if public_url.startswith("http://"):
                    public_url = "https://" + public_url[len("http://"):]
                # Ensure the publicly exposed proxy is protected by a PIN.
                if not PROXY_PIN:
                    PROXY_PIN = str(__import__("secrets").randbelow(900000) + 100000)
                print("\nPUBLIC HTTPS LINK (send this to your colleague):")
                print(f"{public_url}/proxy-home")
                print(f"Proxy PIN: {PROXY_PIN}")
            except Exception as e:
                print(f"Could not start ngrok tunnel: {e}")
                print("The local and same-Wi-Fi links may still work.")
        else:
            print("No ngrok token entered; public link was not created.")
    else:
        print("pyngrok is not installed. Run: pip install pyngrok")

    if PROXY_PIN:
        print("PIN protection: ENABLED")
    print("=" * 54)

    try:
        app.run(host="0.0.0.0", port=PORT, debug=False, threaded=True, use_reloader=False)
    except KeyboardInterrupt:
        print("Server stopped.")
    finally:
        if tunnel is not None and ngrok is not None:
            try:
                ngrok.disconnect(tunnel.public_url)
                ngrok.kill()
            except Exception:
                pass