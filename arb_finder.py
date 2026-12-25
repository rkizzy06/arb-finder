#!/usr/bin/env python3
"""
Arb finder: cross-book sports arbitrage using The Odds API (v4).

Run:   python3 arb_finder.py
Needs: Python 3.9+ and nothing else. It opens a page in your browser.

How it is laid out
  1. Odds math          implied probability, return, exchange fees
  2. Arb search         h2h, spreads, totals, and middles
  3. The Odds API       fetching, errors, credits
  4. Sample data        lets the page work before you add a key
  5. Local web server   serves the page on 127.0.0.1 only
  6. The page           HTML, CSS, JavaScript

Your API key is read from the ODDS_API_KEY environment variable, or from
API_KEY.txt beside this file. Pasting it into the page writes API_KEY.txt.
"""
import argparse
import json
import os
import ssl
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from datetime import datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from itertools import product
from pathlib import Path

API_BASE = os.environ.get("ODDS_API_BASE", "https://api.the-odds-api.com")
KEY_FILE = Path(__file__).resolve().parent / "API_KEY.txt"

FLOOR = -0.03  # keep near misses down to -3% so an empty scan still tells you something
MARKETS = ("h2h", "spreads", "totals")
REGIONS = ("us", "us2", "us_ex", "uk", "eu", "au")

# Not licensed by any US state.
OFFSHORE = {"betonlineag", "betus", "bovada", "lowvig", "mybookieag", "betanysports", "betwhale"}

# Charge a fee on winnings. Kalshi is handled separately, with its own formula.
EXCHANGES = {"novig", "prophetx", "polymarket", "polymarket_us", "betopenly", "limitless",
             "matchbook", "smarkets"}
KALSHI_RATE = 0.07  # taker fee per contract = 0.07 * P * (1 - P); some series differ


# ---------------------------------------------------------------- 1. Odds math

def american_to_decimal(a):
    a = float(a)
    return 1 + (a / 100 if a > 0 else 100 / -a)


def is_exchange(book):
    return book in EXCHANGES or book.startswith("betfair_ex")


def net_price(book, price, exchange_fee):
    """Decimal odds after fees. A $1 stake returns this much in total if it wins."""
    if book == "kalshi":
        p = 1 / price
        return 1 / (p + KALSHI_RATE * p * (1 - p))
    if is_exchange(book):
        return 1 + (price - 1) * (1 - exchange_fee)
    return price


def arb_return(prices):
    """
    Guaranteed return on total stake.

    Stake each leg in proportion to 1/price and every outcome pays the same:
    payout = total / sum(1/price), so return = 1 / sum(1/price) - 1.
    Positive exactly when the implied probabilities sum to less than 1.
    """
    return 1 / sum(1 / p for p in prices) - 1


# --------------------------------------------------------------- 2. Arb search

def parse_time(s):
    return datetime.fromisoformat(s.replace("Z", "+00:00")).timestamp()


def best_combo(sides):
    """
    Best price for each leg, using at least two different books.

    `sides` is one list of quotes per outcome. An "arb" inside a single book is
    a bad price, so if one book tops every leg, swap in the runner-up that
    costs the least. Returns None when only one book quotes the market.
    """
    if not all(sides):
        return None
    best = [max(s, key=lambda q: q["net"]) for s in sides]
    if len({q["book"] for q in best}) > 1:
        return best
    book, options = best[0]["book"], []
    for i, side in enumerate(sides):
        others = [q for q in side if q["book"] != book]
        if others:
            options.append(best[:i] + [max(others, key=lambda q: q["net"])] + best[i + 1:])
    return max(options, key=lambda c: arb_return([q["net"] for q in c])) if options else None


def collect_quotes(event, market_key, now, opts):
    """Yield (book, [quotes]) for each usable copy of one market."""
    for bk in event.get("bookmakers", []):
        if bk["key"] in opts["books_off"]:
            continue
        for m in bk.get("markets", []):
            if m.get("key") != market_key:
                continue
            stamp = m.get("last_update") or bk.get("last_update")
            age = max(0, now - parse_time(stamp)) if stamp else None
            # Suspended markets stay in the feed for up to 15 minutes with an
            # old timestamp. They are the main source of fake arbs.
            if opts["max_age"] and (age is None or age > opts["max_age"]):
                continue
            quotes = []
            for o in m.get("outcomes", []):
                price = o.get("price")
                if not price or price <= 1:
                    continue
                quotes.append({
                    "book": bk["key"], "title": bk.get("title", bk["key"]),
                    "name": o["name"], "point": o.get("point"), "price": price,
                    "net": net_price(bk["key"], price, opts["exchange_fee"]),
                    "age": age, "limit": o.get("bet_limit"),
                    "link": o.get("link") or m.get("link") or bk.get("link"),
                })
            yield bk["key"], quotes


def search_h2h(event, now, opts):
    home, away = event.get("home_team"), event.get("away_team")
    groups, draw_quoted = {}, False
    for _, quotes in collect_quotes(event, "h2h", now, opts):
        names = frozenset(q["name"] for q in quotes)
        draw_quoted |= "Draw" in names
        # Only pool books that quote the same set of outcomes. Mixing a 3-way
        # price with a 2-way price leaves the draw uncovered.
        if names in ({home, away}, {home, away, "Draw"}):
            groups.setdefault(names, []).extend(quotes)
    for names, quotes in groups.items():
        if len(names) == 2 and event["sport_key"].startswith("soccer"):
            continue  # draw price missing, so this can't be a full cover
        order = [home] + (["Draw"] if "Draw" in names else []) + [away]
        combo = best_combo([[q for q in quotes if q["name"] == n] for n in order])
        if combo:
            yield combo, {"draw_rules": len(names) == 2 and draw_quoted}


def search_lines(event, market_key, now, opts):
    """
    Spreads and totals. Two legs cover every result when the gap is >= 0:
      spreads: home point + away point      (-2.5 and +3.5 -> gap 1)
      totals:  under point - over point     (over 44, under 45 -> gap 1)
    Gap 0 is a plain arb. A positive gap is a middle: both legs can win.
    """
    a_name, b_name = (("Over", "Under") if market_key == "totals"
                      else (event.get("home_team"), event.get("away_team")))
    a_side, b_side = {}, {}
    for _, quotes in collect_quotes(event, market_key, now, opts):
        for q in quotes:
            if q["point"] is None:
                continue
            side = a_side if q["name"] == a_name else b_side if q["name"] == b_name else None
            if side is not None:
                side.setdefault(q["point"], []).append(q)

    lines, middles = [], []
    for (pa, qa), (pb, qb) in product(a_side.items(), b_side.items()):
        gap = pb - pa if market_key == "totals" else pa + pb
        if gap < 0:
            continue
        combo = best_combo([qa, qb])
        if not combo:
            continue
        r = arb_return([q["net"] for q in combo])
        if gap == 0:
            # Whole-number lines can push, quarter lines can half-push.
            lines.append((r, combo, {"push": (pa * 2) % 2 != 1}))
        elif r > 0:
            middles.append((r, combo, {"middle": True}))

    # Every winning line, or just the closest miss.
    winners = [x for x in lines if x[0] > 0]
    keep = winners or sorted(lines, key=lambda x: x[0])[-1:]
    if middles:
        keep.append(max(middles, key=lambda x: x[0]))
    for _, combo, flags in keep:
        yield combo, flags


def find_opportunities(events, fetched_at, opts):
    out = []
    for ev in events:
        start = parse_time(ev["commence_time"])
        live = start <= time.time()
        if live and not opts["live"]:
            continue
        for mk in MARKETS:
            found = (search_h2h(ev, fetched_at, opts) if mk == "h2h"
                     else search_lines(ev, mk, fetched_at, opts))
            for combo, flags in found:
                r = arb_return([q["net"] for q in combo])
                if r < FLOOR:
                    continue
                ages = [q["age"] for q in combo if q["age"] is not None]
                out.append({
                    "id": "|".join([ev["id"], mk] + [f"{q['book']}:{q['point']}" for q in combo]),
                    "sport": ev.get("sport_title", ev["sport_key"]), "sport_key": ev["sport_key"],
                    "home": ev.get("home_team"), "away": ev.get("away_team"),
                    "start": start, "live": live, "market": mk, "ret": r,
                    "age": max(ages) if ages else None,
                    "offshore": any(q["book"] in OFFSHORE for q in combo),
                    "legs": combo, **flags,
                })
    return sorted(out, key=lambda o: -o["ret"])


# ------------------------------------------------------------- 3. The Odds API

class ApiError(Exception):
    def __init__(self, message, fatal=False):
        super().__init__(message)
        self.fatal = fatal  # stop the scan: every later request would fail too


def load_key():
    key = os.environ.get("ODDS_API_KEY", "").strip()
    if not key and KEY_FILE.exists():
        key = KEY_FILE.read_text().strip()
    return key


def save_key(key):
    fd = os.open(KEY_FILE, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w") as f:
        f.write(key + "\n")
    os.chmod(KEY_FILE, 0o600)


def tls_context():
    try:
        import certifi
        return ssl.create_default_context(cafile=certifi.where())
    except ImportError:
        return ssl.create_default_context()


def api_get(path, key, params=None):
    """GET one endpoint. The key goes in a header so it never lands in a URL or log."""
    url = f"{API_BASE}/v4/{path}"
    if params:
        url += "?" + urllib.parse.urlencode(params)
    req = urllib.request.Request(url, headers={"x-api-key": key, "Accept": "application/json",
                                               "User-Agent": "arb-finder/1.0"})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(req, timeout=20, context=tls_context()) as r:
                credits = {k: r.headers.get(f"x-requests-{k}") for k in ("remaining", "used", "last")}
                return json.load(r), credits
        except urllib.error.HTTPError as e:
            if e.code == 429 and attempt < 2:
                time.sleep(2 * (attempt + 1))
                continue
            try:
                detail = json.load(e).get("message", "")
            except (ValueError, AttributeError):
                detail = ""
            if e.code == 401:
                raise ApiError(detail or "The key was rejected, or it is out of credits.", True)
            if e.code == 429:
                raise ApiError("Rate limited. Wait a few seconds and scan fewer sports.", True)
            raise ApiError(detail or f"The Odds API returned error {e.code}.")
        except urllib.error.URLError as e:
            if isinstance(e.reason, ssl.SSLCertVerificationError):
                raise ApiError("Python can't verify the site's certificate. On a Mac, open "
                               "Applications > Python and run Install Certificates.command.", True)
            raise ApiError(f"Couldn't reach The Odds API: {e.reason}", True)
        except (TimeoutError, OSError):
            raise ApiError("The Odds API took too long to answer.")


def fetch_odds(key, sport, regions, markets):
    # US books quote American odds, and the decimal version of -110 may arrive
    # rounded (1.91, not 1.9091), which overstates thin arbs. So ask for the native format.
    american = all(r.startswith("us") for r in regions)
    events, credits = api_get(f"sports/{urllib.parse.quote(sport, safe='')}/odds", key, {
        "regions": ",".join(regions), "markets": ",".join(markets), "dateFormat": "iso",
        "oddsFormat": "american" if american else "decimal",
        "includeLinks": "true", "includeBetLimits": "true",
    })
    if american:
        for ev in events:
            for bk in ev.get("bookmakers", []):
                for m in bk.get("markets", []):
                    for o in m.get("outcomes", []):
                        if o.get("price"):
                            o["price"] = american_to_decimal(o["price"])
    return events, credits


# -------------------------------------------------------------- 4. Sample data

def sample_events():
    """Invented games and prices, in the exact shape the API returns."""
    now = datetime.now(timezone.utc)

    def iso(**kw):
        return (now + timedelta(**kw)).strftime("%Y-%m-%dT%H:%M:%SZ")

    names = {"draftkings": "DraftKings", "fanduel": "FanDuel", "betmgm": "BetMGM",
             "betrivers": "BetRivers", "bovada": "Bovada", "betus": "BetUS", "kalshi": "Kalshi"}

    def event(i, key, title, home, away, start, rows):
        books = {}
        for book, market, age, *outs in rows:
            books.setdefault(book, []).append({
                "key": market, "last_update": iso(seconds=-age),
                "outcomes": [dict(name=o[0], price=american_to_decimal(o[1]),
                                  **({"point": o[2]} if len(o) > 2 else {})) for o in outs]})
        return {"id": f"sample{i}", "sport_key": key, "sport_title": title, "home_team": home,
                "away_team": away, "commence_time": iso(**start),
                "bookmakers": [{"key": k, "title": names[k], "markets": m} for k, m in books.items()]}

    G, F, H, P = "Harbor City Gulls", "Fairmont Foxes", "Port Ellis Herons", "Pine Valley Stags"
    R, C, K, O = "Riverton", "Castle Rovers", "D. Okafor", "L. Brandt"
    return [
        event(1, "americanfootball_nfl", "NFL", G, F, {"hours": 21}, [
            ("draftkings", "h2h", 35, (G, 118), (F, -138)), ("fanduel", "h2h", 48, (G, 104), (F, -112)),
            ("betmgm", "h2h", 52, (G, 110), (F, -130)),
            ("draftkings", "spreads", 35, (G, -105, 2.5), (F, -115, -2.5)),
            ("fanduel", "spreads", 48, (G, 102, 3.5), (F, -124, -3.5)),
            ("betmgm", "totals", 52, ("Over", -105, 44.5), ("Under", -115, 44.5)),
            ("betrivers", "totals", 40, ("Over", -118, 44.5), ("Under", 107, 44.5))]),
        event(2, "basketball_nba", "NBA", H, P, {"hours": 5}, [
            ("draftkings", "spreads", 28, (H, -110, -4), (P, -110, 4)),
            ("fanduel", "spreads", 41, (H, 108, -4), (P, -128, 4)),
            ("betrivers", "spreads", 37, (H, -122, -4), (P, 101, 4)),
            ("betmgm", "h2h", 44, (H, -175), (P, 148)), ("bovada", "h2h", 58, (H, -155), (P, 135)),
            ("kalshi", "h2h", 12, (H, -150), (P, 145)),
            ("draftkings", "totals", 28, ("Over", -108, 226.5), ("Under", -112, 226.5)),
            ("betmgm", "totals", 44, ("Over", -115, 226.5), ("Under", -105, 226.5))]),
        event(3, "soccer_epl", "EPL", R, C, {"hours": 40}, [
            ("draftkings", "h2h", 50, (R, 165), ("Draw", 235), (C, 170)),
            ("fanduel", "h2h", 55, (R, 155), ("Draw", 260), (C, 185)),
            ("betmgm", "h2h", 47, (R, 172), ("Draw", 240), (C, 160))]),
        event(4, "mma_mixed_martial_arts", "MMA", K, O, {"days": 3}, [
            ("betrivers", "h2h", 61, (K, -165), (O, 162)), ("betus", "h2h", 44, (K, -138), (O, 118)),
            ("fanduel", "h2h", 39, (K, -152), (O, 126))]),
        event(5, "icehockey_nhl", "NHL", "Glacier Bay", "Summit", {"hours": 7}, [
            ("draftkings", "h2h", 30, ("Glacier Bay", 145), ("Summit", -170)),
            ("fanduel", "h2h", 44, ("Glacier Bay", 128), ("Summit", -142)),
            ("betmgm", "h2h", 780, ("Glacier Bay", 190), ("Summit", -230))]),
        event(6, "basketball_ncaab", "NCAAB", "Eastlake", "Marlow", {"minutes": -50}, [
            ("draftkings", "h2h", 25, ("Eastlake", 210), ("Marlow", -260)),
            ("betrivers", "h2h", 31, ("Eastlake", 150), ("Marlow", -178))]),
    ]


# --------------------------------------------------------- 5. Local web server

LOCK = threading.Lock()
STATE = {"events": sample_events(), "fetched_at": time.time(), "sample": True, "credits": None}


def run_scan(body):
    key = load_key()
    if not key:
        raise ApiError("Add your API key first.")
    sports = [str(s) for s in body.get("sports", [])]
    regions = [r for r in REGIONS if r in body.get("regions", [])]
    markets = [m for m in MARKETS if m in body.get("markets", [])]
    if not (sports and regions and markets):
        raise ApiError("Pick at least one sport, one region and one bet type.")
    events, errors, credits, spent, done = [], [], None, 0, 0
    for i, sport in enumerate(sports):
        if i:
            time.sleep(0.25)
        try:
            got, credits = fetch_odds(key, sport, regions, markets)
            stamp = time.time()
            for ev in got:
                ev["_at"] = stamp
            events += got
            spent += int(float(credits["last"] or 0))
            done += 1
        except ApiError as e:
            errors.append(f"{sport}: {e}")
            if e.fatal:
                break
    if not done:
        raise ApiError(errors[0].split(": ", 1)[1])
    with LOCK:
        STATE.update(events=events, fetched_at=time.time(), sample=False, credits=credits)
    return {"events": len(events), "spent": spent, "errors": errors}


def run_find(body):
    opts = {"books_off": set(body.get("books_off", [])), "live": bool(body.get("live")),
            "max_age": float(body.get("max_age") or 0),
            "exchange_fee": min(max(float(body.get("exchange_fee") or 0), 0), 50) / 100}
    with LOCK:
        snap = dict(STATE)
    opps = []
    for ev in snap["events"]:
        opps += find_opportunities([ev], ev.get("_at", snap["fetched_at"]), opts)
    books = {b["key"]: b.get("title", b["key"]) for ev in snap["events"] for b in ev.get("bookmakers", [])}
    return {"opps": sorted(opps, key=lambda o: -o["ret"]), "sample": snap["sample"],
            "fetched_at": snap["fetched_at"], "credits": snap["credits"], "events": len(snap["events"]),
            "has_key": bool(load_key()),
            "books": [{"key": k, "title": t, "offshore": k in OFFSHORE}
                      for k, t in sorted(books.items(), key=lambda x: x[1].lower())]}


def run_sports(_):
    key = load_key()
    if not key:
        raise ApiError("Add your API key first.")
    sports, _ = api_get("sports", key)
    return [{"key": s["key"], "title": s["title"], "group": s["group"]}
            for s in sports if s.get("active") and not s.get("has_outrights")]


def run_key(body):
    key = str(body.get("key", "")).strip()
    if not key.isalnum():
        raise ApiError("That doesn't look like an API key. It should be letters and numbers only.")
    api_get("sports", key)  # free call: proves the key works before saving it
    save_key(key)
    os.environ.pop("ODDS_API_KEY", None)
    return {"ok": True}


ROUTES = {"/api/scan": run_scan, "/api/find": run_find, "/api/sports": run_sports, "/api/key": run_key}


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *_):
        pass

    def reply(self, code, body, kind="application/json"):
        data = body.encode() if isinstance(body, str) else json.dumps(body).encode()
        self.send_response(code)
        self.send_header("Content-Type", kind + "; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def is_local(self):
        return self.headers.get("Host", "").rsplit(":", 1)[0] in ("127.0.0.1", "localhost")

    def do_GET(self):
        if self.is_local() and self.path.split("?")[0] == "/":
            return self.reply(200, PAGE, "text/html")
        self.reply(404, {"error": "Not found"})

    def do_POST(self):
        # The custom header stops other websites from spending your credits.
        fn = ROUTES.get(self.path)
        if not fn or not self.is_local() or self.headers.get("X-Arb-Finder") != "1":
            return self.reply(404, {"error": "Not found"})
        try:
            size = min(int(self.headers.get("Content-Length") or 0), 100_000)
            self.reply(200, fn(json.loads(self.rfile.read(size) or b"{}")))
        except ApiError as e:
            self.reply(400, {"error": str(e)})
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception as e:  # show the problem on the page instead of hanging it
            self.reply(500, {"error": f"{type(e).__name__}: {e}"})


# ----------------------------------------------------------------- 6. The page

PAGE = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><title>Arb finder</title>
<meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="data:,">
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Barlow:wght@400;500;600&family=Barlow+Condensed:wght@500;600&display=swap">
<style>
:root{color-scheme:light dark;--bg:light-dark(#fff,#180d11);--ink:light-dark(#24121a,#f6eaee);--soft:light-dark(#6f5560,#bfa3ad);
--line:light-dark(#e6d8dd,#43292f);--field:light-dark(#fbf4f6,#25151a);--claret:#7a1230;--hot:light-dark(#7a1230,#ff9db5);--sky:#8fd3ff}
*{box-sizing:border-box;min-width:0}
body{margin:0;background:var(--bg);color:var(--ink);font:16px/1.5 Barlow,system-ui,sans-serif;overflow-x:clip}
h1,h2,h3,p,fieldset{margin:0;padding:0;border:0}
.num{font-family:"Barlow Condensed","Arial Narrow",Barlow,sans-serif;font-weight:600;font-variant-numeric:tabular-nums}
button,input,select{font:inherit;color:inherit}
button{cursor:pointer;min-height:44px;border-radius:8px;border:1px solid var(--line);background:transparent;padding:0 14px}
input[type=number],input[type=text],input[type=password],select{height:44px;width:100%;border:1px solid var(--line);border-radius:8px;background:var(--bg);padding:0 10px}
:focus-visible{outline:3px solid var(--sky);outline-offset:2px}
.wrap{max-width:1240px;margin:auto;padding-inline:max(16px,3vw)}
[hidden]{display:none!important}

header{background:var(--claret);color:#fff;padding-block:24px 28px}
.top{display:flex;flex-wrap:wrap;gap:6px 24px;align-items:baseline;justify-content:space-between}
h1{font-size:34px;line-height:1.05;font-weight:600}
#status{color:#f3cdd8}
.strip{position:relative;margin-top:18px}
#dots{display:block;width:100%;height:150px;overflow:visible}
#dots text{fill:#f3cdd8;font-size:14px}
#dots circle{cursor:pointer}
.range{position:absolute;left:0;right:0;bottom:24px;height:0}
.range input{position:absolute;left:-11px;width:calc(100% + 22px);top:-11px;height:22px;margin:0;appearance:none;-webkit-appearance:none;background:none;pointer-events:none}
.range input::-webkit-slider-thumb{-webkit-appearance:none;pointer-events:auto;width:22px;height:22px;border-radius:50%;background:var(--sky);border:3px solid #fff;cursor:ew-resize}
.range input::-moz-range-thumb{pointer-events:auto;width:16px;height:16px;border-radius:50%;background:var(--sky);border:3px solid #fff;cursor:ew-resize}
.filter{display:flex;flex-wrap:wrap;gap:12px;align-items:end;margin-top:20px}
.filter label{width:172px}
.filter input{background:#fff;color:#24121a;border-color:#fff}
.filter button{border-color:#c57c90}
.filter button[aria-pressed=true]{background:#fff;color:var(--claret);border-color:#fff}

main{display:grid;grid-template-columns:330px minmax(0,1fr);gap:36px;padding-block:28px 64px}
label,legend{display:block;font-weight:500;font-size:15px}
label>input,label>select{margin-top:4px;font-weight:400}
aside{display:grid;gap:22px;align-content:start}
.two{display:grid;grid-template-columns:1fr 1fr;gap:12px}
.chips{display:flex;flex-wrap:wrap;gap:8px;margin-top:8px}
.tall{max-height:236px;overflow-y:auto;padding:3px}
.chip{position:relative}
.chip input{position:absolute;inset:0;opacity:0;width:100%;height:100%;margin:0;cursor:pointer}
.chip span{display:block;padding:8px 12px;border:1px solid var(--line);border-radius:8px;font-size:15px;line-height:1.3;color:var(--soft)}
.chip input:checked+span{background:var(--ink);border-color:var(--ink);color:var(--bg)}
.chip input:focus-visible+span{outline:3px solid var(--sky);outline-offset:2px}
.go{background:var(--claret);color:#fff;border:0;font-weight:600;width:100%;min-height:50px}
.go:disabled{opacity:.55;cursor:default}
.hint{color:var(--soft);font-size:14px;margin-top:6px}
.err{background:light-dark(#ffe4ea,#4a1524);padding:10px 12px;border-radius:8px}
.check{display:flex;gap:10px;align-items:center;min-height:44px;font-weight:400}
.check input{width:20px;height:20px;margin:0;accent-color:var(--claret)}
.link{border:0;padding:0;min-height:32px;text-decoration:underline;font-size:14px;color:var(--soft)}

.bar{display:flex;flex-wrap:wrap;gap:12px;align-items:end;margin-bottom:8px}
.bar h2{font-size:22px;flex:1 1 190px;line-height:1.2;padding-bottom:8px}
.bar label{width:142px}
.opp{display:grid;grid-template-columns:136px minmax(0,1fr);gap:6px 20px;padding-block:22px;border-top:1px solid var(--line)}
.opp.flash{background:var(--field)}
.ret{font-size:38px;line-height:1;color:var(--hot)}
.opp.neg .ret{color:var(--soft)}
.opp h3{font-size:19px;line-height:1.25;font-weight:600}
.meta{color:var(--soft);font-size:15px}
.legs{margin-top:12px;display:grid}
.leg{display:grid;grid-template-columns:minmax(0,1.5fr) minmax(0,1fr) 62px 118px;gap:12px;align-items:center;padding:7px 12px;background:var(--field)}
.leg+.leg{border-top:2px solid var(--bg)}
.leg .odds{font-size:22px;text-align:right}
.leg a{color:inherit}
.stake{position:relative}.stake::before{content:"$";position:absolute;left:10px;top:9px;color:var(--soft)}
.stake input{padding-left:22px}
.pay{margin-top:10px}
.notes{margin:8px 0 0;padding-left:18px;color:var(--soft);font-size:15px}
.empty{padding-block:32px;border-top:1px solid var(--line);max-width:60ch}
@media(max-width:860px){main{grid-template-columns:minmax(0,1fr)}}
@media(max-width:560px){.opp{grid-template-columns:minmax(0,1fr)}.leg{grid-template-columns:minmax(0,1fr) 62px 104px;gap:2px 10px}
.leg .bk{grid-column:1;grid-row:2}.leg .odds,.leg .stake{grid-row:1/3}.leg .stake{align-self:center}.filter label{width:calc(50% - 6px)}}
@media(prefers-reduced-motion:reduce){*{transition:none!important;scroll-behavior:auto!important}}
</style></head><body>

<header><div class="wrap">
  <div class="top"><h1>Arb finder</h1><p id="status" role="status">Loading</p></div>
  <div class="strip">
    <svg id="dots" role="img" aria-label="Each dot is one opportunity, placed by its return"></svg>
    <div class="range">
      <input type="range" id="rmin" min="-3" max="10" step="0.1" aria-label="Minimum return">
      <input type="range" id="rmax" min="-3" max="10" step="0.1" aria-label="Maximum return">
    </div>
  </div>
  <div class="filter">
    <label for="min">Minimum return %<input type="number" id="min" step="0.1"></label>
    <label for="max">Maximum return %<input type="number" id="max" step="0.1" placeholder="No limit"></label>
    <span class="chips" id="presets"></span>
  </div>
</div></header>

<main class="wrap">
  <aside>
    <form id="keyform" hidden>
      <label for="key">The Odds API key<input type="password" id="key" autocomplete="off" spellcheck="false"></label>
      <p class="hint">Saved to API_KEY.txt on this computer. Checking it costs no credits.</p>
      <button style="margin-top:8px">Save key</button>
    </form>
    <div id="scanbox" style="display:grid;gap:22px">
      <fieldset><legend>Sports</legend>
        <input type="text" id="sq" placeholder="Search sports" aria-label="Search sports" style="margin-top:4px">
        <div class="chips tall" id="sports"></div></fieldset>
      <fieldset><legend>Bet types</legend><div class="chips" id="markets"></div></fieldset>
      <fieldset><legend>Regions</legend><div class="chips" id="regions"></div></fieldset>
      <div><button class="go" id="scan" type="button">Scan</button><p class="hint" id="cost"></p></div>
      <p class="err" id="err" role="alert" hidden></p>
    </div>
    <fieldset><legend>Books you can use</legend><div class="chips" id="books"></div>
      <p class="hint">Changing anything below the Scan button reuses the last scan, so it costs no credits.</p></fieldset>
    <div class="two">
      <label for="age">Oldest price<select id="age"><option value="90">90 seconds</option><option value="180">3 minutes</option><option value="300">5 minutes</option><option value="0">Any age</option></select></label>
      <label for="fee">Exchange fee %<input type="number" id="fee" min="0" max="50" step="0.5"></label>
    </div>
    <p class="hint" style="margin-top:-14px">The fee is charged on winnings at exchanges such as Novig or ProphetX. Set it to your real rate. Kalshi uses its own standard taker formula.</p>
    <label class="check"><input type="checkbox" id="live">Include games in progress</label>
    <button class="link" type="button" id="rekey" style="justify-self:start">Change API key</button>
  </aside>
  <section aria-label="Results">
    <div class="bar"><h2 id="count"></h2>
      <label for="total">Total stake $<input type="number" id="total" min="1" step="10"></label>
      <label for="round">Round stakes<select id="round"><option value="0">To the cent</option><option value="1">To $1</option><option value="5">To $5</option></select></label>
      <label for="sort">Sort by<select id="sort"><option value="ret">Return</option><option value="start">Start time</option><option value="age">Freshest price</option></select></label>
    </div>
    <div id="list"></div>
  </section>
</main>

<script>{
const $ = id => document.getElementById(id);
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const money = n => (n < 0 ? '-$' : '$') + Math.abs(n).toLocaleString('en-US', {minimumFractionDigits:2, maximumFractionDigits:2});
const pct = r => (r >= 0 ? '+' : '') + (r * 100).toFixed(2) + '%';
const amer = d => d >= 2 ? '+' + Math.round((d - 1) * 100) : '-' + Math.round(100 / (d - 1));
const ageText = s => s == null ? 'age unknown' : s < 90 ? Math.round(s) + 's old' : Math.round(s / 60) + 'm old';
const signed = p => (p > 0 ? '+' : '') + p;

const MARKETS = {h2h:'Moneyline', spreads:'Spread', totals:'Total'};
const REGIONS = {us:'US', us2:'US, more books', us_ex:'US exchanges', uk:'UK', eu:'Europe', au:'Australia'};
const PRESETS = [['Any arb', 0, null], ['1% and up', 1, null], ['2% to 5%', 2, 5], ['Near misses', -3, 0]];
const USUAL = ['americanfootball_nfl', 'basketball_nba', 'icehockey_nhl'];
const NOTES = [
  ['boxing_', 'Check how each book settles a draw. Some refund it, some grade it a loss.'],
  ['mma_', 'Check how each book settles a draw or no contest.'],
  ['tennis_', 'Books settle retirements differently. Compare the rules first.'],
  ['baseball_', 'Check the pitcher and shortened-game rules at both books.']];

// Preferences only. The API key never comes back to this page.
const pref = {min:0, max:null, total:100, round:0, sort:'ret', age:180, fee:2, live:false,
  sports:null, markets:['h2h','spreads','totals'], regions:['us'], booksOff:null};
try { Object.assign(pref, JSON.parse(localStorage.getItem('arb') || '{}')); } catch {}
const keep = () => { try { localStorage.setItem('arb', JSON.stringify(pref)); } catch {} };

let data = {opps:[], books:[]}, sports = [], busy = false;
const own = {};                 // per-card total, set when you edit one stake

async function call(path, body = {}) {
  let r;
  try { r = await fetch(path, {method:'POST', headers:{'Content-Type':'application/json','X-Arb-Finder':'1'}, body:JSON.stringify(body)}); }
  catch { throw Error('The app has stopped. Run python3 arb_finder.py again.'); }
  const j = await r.json();
  if (!r.ok) throw Error(j.error);
  return j;
}
const fail = m => { $('err').hidden = !m; $('err').textContent = m || ''; };

// ---- stakes
function plan(o) {
  const inv = o.legs.reduce((s, l) => s + 1 / l.net, 0), T = own[o.id] ?? pref.total, step = pref.round;
  const stakes = o.legs.map(l => { const s = T / (l.net * inv); return step ? Math.max(step, Math.round(s / step) * step) : Math.round(s * 100) / 100; });
  const spent = stakes.reduce((a, b) => a + b, 0), pays = stakes.map((s, i) => s * o.legs[i].net - spent);
  return {stakes, spent, low:Math.min(...pays), high:Math.max(...pays)};
}

// ---- results
const inRange = o => { const r = o.ret * 100; return r >= pref.min - 1e-9 && (pref.max == null || r <= pref.max + 1e-9); };
function lineText(o) {
  if (o.market === 'h2h') return 'Moneyline' + (o.legs.length === 3 ? ', 3-way' : '');
  if (o.middle) return MARKETS[o.market] + ' middle';
  return o.market === 'totals' ? 'Total ' + o.legs[0].point : 'Spread ' + signed(o.legs[0].point) + ' / ' + signed(o.legs[1].point);
}
function notes(o) {
  const n = [];
  if (o.ret >= .05) n.push('Returns this high are usually a wrong or stale price. Confirm both prices before betting.');
  if (o.middle) n.push('Both bets win if the result lands between the two lines.');
  if (o.push) n.push('If the result lands exactly on the line, bets are refunded and you roughly break even.');
  if (o.draw_rules) n.push('Another book prices the draw here. Check what happens to these bets if it is a draw.');
  if (o.offshore) n.push('Uses an offshore book, with no US regulator if it voids a bet or holds a payout.');
  if (o.live) n.push('In progress. Prices can move before the second bet is placed.');
  if (o.market === 'h2h' || o.sport_key.startsWith('baseball_')) for (const [k, t] of NOTES) if (o.sport_key.startsWith(k)) n.push(t);
  return n;
}
function payText(o) {
  const p = plan(o), flat = p.high - p.low < .05;
  return `Stake <b>${money(p.spent)}</b> in total. ${p.low >= 0 ? 'Profit' : 'Result'} <b>${money(p.low)}</b>${flat ? '' : ' to <b>' + money(p.high) + '</b>'} ${o.legs.length > 2 ? 'whichever result wins' : 'whichever side wins'}.`;
}
function card(o, i) {
  const p = plan(o), when = new Date(o.start * 1000).toLocaleString([], {weekday:'short', month:'short', day:'numeric', hour:'numeric', minute:'2-digit'});
  const legs = o.legs.map((l, k) => {
    const what = esc(l.name) + (l.point == null ? '' : ' ' + (o.market === 'spreads' ? signed(l.point) : l.point));
    const book = /^https:\/\//.test(l.link || '') ? `<a href="${esc(l.link)}" target="_blank" rel="noopener noreferrer">${esc(l.title)}</a>` : esc(l.title);
    const fee = l.net < l.price - 1e-9 ? ', after fee ' + amer(l.net) : '';
    return `<div class="leg"><b>${what}</b><span class="bk meta">${book}, ${ageText(l.age)}${fee}${l.limit ? ', limit $' + Math.round(l.limit).toLocaleString('en-US') : ''}</span>
      <span class="odds num" title="${l.price.toFixed(3)} decimal">${amer(l.price)}</span>
      <span class="stake"><input type="number" min="0" step="any" data-i="${i}" data-k="${k}" value="${p.stakes[k].toFixed(pref.round ? 0 : 2)}" aria-label="Stake on ${what}"></span></div>`; }).join('');
  const n = notes(o);
  return `<article class="opp${o.ret < 0 ? ' neg' : ''}" id="o${i}"><div class="ret num">${pct(o.ret)}</div><div>
    <h3>${esc(o.away)} at ${esc(o.home)}</h3><p class="meta">${esc(o.sport)}, ${lineText(o)}, ${o.live ? 'in progress' : when}</p>
    <div class="legs">${legs}</div><p class="pay">${payText(o)}</p>${n.length ? `<ul class="notes">${n.map(t => `<li>${t}</li>`).join('')}</ul>` : ''}</div></article>`;
}
function renderList() {
  const by = {ret:(a, b) => b.ret - a.ret, start:(a, b) => a.start - b.start, age:(a, b) => (a.age ?? 1e9) - (b.age ?? 1e9)}[pref.sort];
  data.opps.sort(by);
  const show = data.opps.map((o, i) => [o, i]).filter(([o]) => inRange(o));
  const arbs = show.filter(([o]) => o.ret > 0).length, miss = show.length - arbs;
  $('count').textContent = `${arbs} ${arbs === 1 ? 'arb' : 'arbs'}` + (miss ? ` and ${miss} near ${miss === 1 ? 'miss' : 'misses'}` : '');
  const best = data.opps.reduce((m, o) => Math.max(m, o.ret), -1);
  $('list').innerHTML = show.slice(0, 200).map(([o, i]) => card(o, i)).join('') ||
    `<div class="empty"><p>${data.opps.length ? `Nothing in this return range. The best available is <b>${pct(best)}</b>.`
      : 'No market came within 3% of an arb with these books and price ages. Try more books, sports or regions.'}</p></div>`;
  if (show.length > 200) $('list').insertAdjacentHTML('beforeend', `<p class="empty">Showing the first 200 of ${show.length}. Narrow the return range to see the rest.</p>`);
}

// ---- return strip
const LO = -3, HI = 10, clamp = v => Math.min(HI, Math.max(LO, v));
function renderDots() {
  const svg = $('dots'), W = svg.clientWidth, H = 150, base = H - 24, x = v => (clamp(v) - LO) / (HI - LO) * W, piles = {};
  const a = x(pref.min), b = x(pref.max ?? HI);
  const ticks = [[-3, 'start', '-3%'], [0, 'middle', 'Break-even'], [2, 'middle', '2%'], [4, 'middle', '4%'], [6, 'middle', '6%'], [8, 'middle', '8%'], [10, 'end', '10%+']];
  svg.innerHTML = `<rect x="${a}" y="0" width="${Math.max(0, b - a)}" height="${base}" fill="#fff" opacity=".1"/>
    <line x1="${x(0)}" x2="${x(0)}" y1="0" y2="${base}" stroke="#f3cdd8" stroke-dasharray="3 4"/>
    <line x1="0" x2="${W}" y1="${base}" y2="${base}" stroke="#c57c90" stroke-width="2"/>` +
    ticks.filter(t => W > 480 || t[0] !== 2).map(([v, an, t]) => `<text x="${x(v)}" y="${H + 6}" text-anchor="${an}">${t}</text>`).join('') +
    data.opps.map((o, i) => { const px = Math.min(W - 7, Math.max(7, x(o.ret * 100))), slot = Math.round(px / 14), n = piles[slot] = (piles[slot] || 0) + 1, on = inRange(o);
      return n > 7 ? '' : `<circle cx="${px}" cy="${base - 9 - n * 14}" r="6" data-i="${i}" fill="${on ? '#fff' : '#c57c90'}" opacity="${on ? 1 : .6}"><title>${esc(o.away)} at ${esc(o.home)}, ${pct(o.ret)}</title></circle>`; }).join('');
}
function renderFilter() {
  $('rmin').value = clamp(pref.min); $('rmax').value = clamp(pref.max ?? HI);
  if (document.activeElement !== $('min')) $('min').value = pref.min;
  if (document.activeElement !== $('max')) $('max').value = pref.max ?? '';
  $('presets').innerHTML = PRESETS.map(([t, a, b], i) => `<button type="button" data-p="${i}" aria-pressed="${pref.min === a && pref.max === b}">${t}</button>`).join('');
}
function refilter() { keep(); renderFilter(); renderList(); renderDots(); }

// ---- settings
const chips = (el, items, on) => { el.innerHTML = items.map(([k, t]) => `<label class="chip"><input type="checkbox" value="${esc(k)}"${on(k) ? ' checked' : ''}><span>${esc(t)}</span></label>`).join(''); };
function renderSports() {
  const q = $('sq').value.trim().toLowerCase(), picked = new Set(pref.sports || []);
  const list = sports.filter(s => !q || (s.title + ' ' + s.group).toLowerCase().includes(q))
    .sort((a, b) => picked.has(b.key) - picked.has(a.key) || USUAL.includes(b.key) - USUAL.includes(a.key) || a.group.localeCompare(b.group));
  chips($('sports'), list.map(s => [s.key, s.title]), k => picked.has(k));
  if (!list.length) $('sports').innerHTML = `<p class="hint">${sports.length ? 'No sport matches that.' : 'Add your key to load the sports in season.'}</p>`;
}
function renderCost() {
  const n = (pref.sports || []).length * pref.markets.length * pref.regions.length;
  $('scan').disabled = busy || !n || !data.has_key;
  $('scan').textContent = busy ? 'Scanning' : 'Scan';
  $('cost').textContent = !data.has_key ? 'Save a key to scan live odds.' : n ? `Uses up to ${n} ${n === 1 ? 'credit' : 'credits'}: sports × bet types × regions.` : 'Pick a sport, a bet type and a region.';
}
function renderStatus() {
  if (data.sample) return $('status').textContent = 'Sample data: invented games and prices';
  const m = Math.floor((Date.now() / 1000 - data.fetched_at) / 60), c = data.credits?.remaining;
  $('status').textContent = `${data.events} games, scanned ${m < 1 ? 'just now' : m + ' min ago'}` + (c != null ? `, ${Number(c).toLocaleString('en-US')} credits left` : '');
}

let seq = 0;
async function find() {
  const me = ++seq;
  const off = pref.booksOff ?? data.books.filter(b => b.offshore).map(b => b.key);
  const d = await call('/api/find', {books_off:off, max_age:pref.age, exchange_fee:pref.fee, live:pref.live});
  if (me !== seq) return;
  const first = !data.books.length && pref.booksOff == null;
  data = d;
  if (first && d.books.some(b => b.offshore)) return find();   // offshore books start switched off
  chips($('books'), d.books.map(b => [b.key, b.title + (b.offshore ? ' (offshore)' : '')]), k => !off.includes(k));
  $('keyform').hidden = d.has_key; $('rekey').hidden = !d.has_key;
  renderStatus(); renderCost(); renderFilter(); renderList(); renderDots();
}
async function loadSports() {
  if (!data.has_key) return renderSports();
  sports = await call('/api/sports');
  const live = new Set(sports.map(s => s.key));
  pref.sports = (pref.sports ?? USUAL).filter(k => live.has(k));
  renderSports(); renderCost();
}

// ---- events
const guard = fn => async e => { try { fail(''); await fn(e); } catch (x) { fail(x.message); } };
$('min').addEventListener('input', e => { if (e.target.value !== '') { pref.min = +e.target.value; refilter(); } });
$('max').addEventListener('input', e => { pref.max = e.target.value === '' ? null : +e.target.value; refilter(); });
$('rmin').addEventListener('input', e => { pref.min = Math.min(+e.target.value, pref.max ?? HI); refilter(); });
$('rmax').addEventListener('input', e => { const v = Math.max(+e.target.value, clamp(pref.min)); pref.max = v >= HI ? null : v; refilter(); });
$('presets').addEventListener('click', e => { const p = PRESETS[e.target.dataset.p]; if (p) { [, pref.min, pref.max] = p; refilter(); } });
$('dots').addEventListener('click', e => { const i = e.target.dataset.i, el = i && $('o' + i); if (el) { el.scrollIntoView({block:'center', behavior:'smooth'}); el.classList.add('flash'); setTimeout(() => el.classList.remove('flash'), 1200); } });
for (const [id, k] of [['total', 'total'], ['round', 'round']]) $(id).addEventListener('input', e => { const v = +e.target.value; if (id === 'total' && !(v > 0)) return; pref[k] = v; for (const x in own) delete own[x]; keep(); renderList(); });
$('sort').addEventListener('input', e => { pref.sort = e.target.value; keep(); renderList(); renderDots(); });
for (const [id, k] of [['age', 'age'], ['fee', 'fee']]) $(id).addEventListener('input', guard(e => { pref[k] = +e.target.value; keep(); return find(); }));
$('live').addEventListener('input', guard(e => { pref.live = e.target.checked; keep(); return find(); }));
$('list').addEventListener('change', e => {   // one stake edited: resize the other legs to match it
  const {i, k} = e.target.dataset; if (i == null || !(+e.target.value > 0)) return;
  const o = data.opps[i]; own[o.id] = +e.target.value * o.legs[k].net * o.legs.reduce((s, l) => s + 1 / l.net, 0);
  $('o' + i).outerHTML = card(o, i);
});
const toggle = (arr, v, on) => on ? [...new Set([...arr, v])] : arr.filter(x => x !== v);
$('markets').addEventListener('change', e => { pref.markets = toggle(pref.markets, e.target.value, e.target.checked); keep(); renderCost(); });
$('regions').addEventListener('change', e => { pref.regions = toggle(pref.regions, e.target.value, e.target.checked); keep(); renderCost(); });
$('sports').addEventListener('change', e => { pref.sports = toggle(pref.sports || [], e.target.value, e.target.checked); keep(); renderCost(); });
$('books').addEventListener('change', guard(e => { const off = pref.booksOff ?? data.books.filter(b => b.offshore).map(b => b.key);
  pref.booksOff = toggle(off, e.target.value, !e.target.checked); keep(); return find(); }));
$('sq').addEventListener('input', renderSports);
$('rekey').addEventListener('click', () => { $('keyform').hidden = false; $('key').focus(); });
$('keyform').addEventListener('submit', e => { e.preventDefault(); guard(async () => { await call('/api/key', {key:$('key').value}); $('key').value = ''; await find(); await loadSports(); })(); });
$('scan').addEventListener('click', guard(async () => {
  busy = true; renderCost();
  try {
    const r = await call('/api/scan', {sports:pref.sports, regions:pref.regions, markets:pref.markets});
    for (const x in own) delete own[x];
    await find();
    if (r.errors.length) fail('Some sports were skipped. ' + r.errors.join(' '));
  } finally { busy = false; renderCost(); }
}));

chips($('markets'), Object.entries(MARKETS), k => pref.markets.includes(k));
chips($('regions'), Object.entries(REGIONS), k => pref.regions.includes(k));
for (const k of ['total', 'round', 'sort', 'age', 'fee']) $(k).value = pref[k];
$('live').checked = pref.live;
const ro = new ResizeObserver(renderDots); ro.observe($('dots'));
setInterval(renderStatus, 30000);
guard(async () => { await find(); await loadSports(); })();
}</script></body></html>
"""


def main():
    ap = argparse.ArgumentParser(description="Find cross-book sports arbitrage with The Odds API.")
    ap.add_argument("--port", type=int, default=8765)
    ap.add_argument("--no-browser", action="store_true", help="don't open the page automatically")
    args = ap.parse_args()
    for port in range(args.port, args.port + 10):
        try:
            server = ThreadingHTTPServer(("127.0.0.1", port), Handler)
            break
        except OSError:
            continue
    else:
        raise SystemExit("No free port found. Try --port 9000.")
    url = f"http://127.0.0.1:{port}"
    print(f"Arb finder is running at {url}\nPress Control-C to stop.")
    if not args.no_browser:
        threading.Timer(0.4, webbrowser.open, [url]).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nStopped.")


if __name__ == "__main__":
    main()
