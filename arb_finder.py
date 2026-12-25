"""
Finds sports betting arbitrage across books using The Odds API.

    python3 arb_finder.py

The API key comes from the ODDS_API_KEY environment variable or API_KEY.txt.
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

HERE = Path(__file__).resolve().parent
KEY_FILE = HERE / "API_KEY.txt"
PAGE_FILE = HERE / "page.html"
API_URL = os.environ.get("ODDS_API_BASE", "https://api.the-odds-api.com")

MARKETS = ["h2h", "spreads", "totals"]
REGIONS = ["us", "us2", "us_ex", "uk", "eu", "au"]
OFFSHORE = {"betonlineag", "betus", "bovada", "lowvig", "mybookieag", "betanysports", "betwhale"}
EXCHANGES = {
    "novig",
    "prophetx",
    "polymarket",
    "polymarket_us",
    "betopenly",
    "limitless",
    "matchbook",
    "smarkets",
}

KALSHI_FEE = 0.07  # standard taker rate, some series are different
MIN_RETURN = -0.03  # keep near misses so an empty scan still shows something


class ApiError(Exception):
    def __init__(self, message, stop_scan=False):
        super().__init__(message)
        self.stop_scan = stop_scan


# Odds math


def american_to_decimal(odds):
    odds = float(odds)
    if odds > 0:
        return 1 + odds / 100
    return 1 + 100 / -odds


def price_after_fees(book, price, exchange_fee):
    if book == "kalshi":
        prob = 1 / price
        return 1 / (prob + KALSHI_FEE * prob * (1 - prob))
    if book in EXCHANGES or book.startswith("betfair_ex"):
        return 1 + (price - 1) * (1 - exchange_fee)
    return price


def arb_return(prices):
    """Guaranteed return when each stake is proportional to 1/price."""
    return 1 / sum(1 / p for p in prices) - 1


def combo_return(combo):
    return arb_return([quote["net"] for quote in combo])


# Finding arbs


def to_timestamp(iso):
    return datetime.fromisoformat(iso.replace("Z", "+00:00")).timestamp()


def best_combo(sides):
    """Best price for each outcome, using at least two books. None if that isn't possible."""
    if not all(sides):
        return None

    best = [max(quotes, key=lambda q: q["net"]) for quotes in sides]
    if len({q["book"] for q in best}) > 1:
        return best

    # One book has the best price on everything, so swap one leg to its closest competitor.
    book = best[0]["book"]
    options = []
    for i, quotes in enumerate(sides):
        others = [q for q in quotes if q["book"] != book]
        if others:
            swap = max(others, key=lambda q: q["net"])
            options.append(best[:i] + [swap] + best[i + 1 :])
    return max(options, key=combo_return, default=None)


def book_enabled(book, choices):
    """Books are on unless switched off. Offshore books are off unless switched on."""
    return choices.get(book, book not in OFFSHORE)


def get_quotes(event, market_key, opts):
    """Return one list of quotes per book, skipping disabled books and old prices."""
    result = []
    for book in event.get("bookmakers", []):
        if not book_enabled(book["key"], opts["books"]):
            continue
        for market in book.get("markets", []):
            if market.get("key") != market_key:
                continue

            updated = market.get("last_update") or book.get("last_update")
            age = max(0, event["fetched_at"] - to_timestamp(updated)) if updated else None
            # Suspended markets stay in the feed for about 15 minutes and look like arbs.
            if opts["max_age"] and (age is None or age > opts["max_age"]):
                continue

            quotes = []
            for outcome in market.get("outcomes", []):
                price = outcome.get("price")
                if not price or price <= 1:
                    continue
                quotes.append(
                    {
                        "book": book["key"],
                        "title": book.get("title", book["key"]),
                        "name": outcome["name"],
                        "point": outcome.get("point"),
                        "price": price,
                        "net": price_after_fees(book["key"], price, opts["exchange_fee"]),
                        "age": age,
                        "limit": outcome.get("bet_limit"),
                        "link": outcome.get("link") or market.get("link") or book.get("link"),
                    }
                )
            result.append(quotes)
    return result


def search_h2h(event, opts):
    home, away = event.get("home_team"), event.get("away_team")
    two_way, three_way = [], []

    # Keep 2-way and 3-way prices apart. Mixing them leaves the draw uncovered.
    for quotes in get_quotes(event, "h2h", opts):
        names = {q["name"] for q in quotes}
        if names == {home, away}:
            two_way += quotes
        elif names == {home, away, "Draw"}:
            three_way += quotes

    def pick(quotes, names):
        return best_combo([[q for q in quotes if q["name"] == name] for name in names])

    found = []
    combo = pick(three_way, [home, "Draw", away])
    if combo:
        found.append((combo, {}))

    # A soccer price with no draw is incomplete.
    if not event["sport_key"].startswith("soccer"):
        combo = pick(two_way, [home, away])
        if combo:
            found.append((combo, {"draw_rules": bool(three_way)}))
    return found


def search_lines(event, market_key, opts):
    """
    Spreads and totals. A pair covers every result when the gap is 0 or more:
        spreads: home point + away point     -2.5 and +3.5 has a gap of 1
        totals:  under point - over point    over 44 and under 45 has a gap of 1
    With a gap above 0 (a middle), both bets can win.
    """
    if market_key == "totals":
        names = ["Over", "Under"]
    else:
        names = [event.get("home_team"), event.get("away_team")]

    by_point = {name: {} for name in names}
    for quotes in get_quotes(event, market_key, opts):
        for q in quotes:
            if q["name"] in by_point and q["point"] is not None:
                by_point[q["name"]].setdefault(q["point"], []).append(q)

    same_line, middles = [], []
    first, second = by_point[names[0]], by_point[names[1]]
    for a, b in product(first, second):
        gap = b - a if market_key == "totals" else a + b
        if gap < 0:
            continue
        combo = best_combo([first[a], second[b]])
        if not combo:
            continue
        if gap == 0:
            can_push = a % 1 != 0.5
            same_line.append((combo, {"push": can_push}))
        elif combo_return(combo) > 0:
            middles.append((combo, {"middle": True}))

    def by_return(item):
        return combo_return(item[0])

    # Show every arb, or the closest miss if there are none, plus the best middle.
    found = [item for item in same_line if by_return(item) > 0]
    if same_line and not found:
        found = [max(same_line, key=by_return)]
    if middles:
        found.append(max(middles, key=by_return))
    return found


def find_opportunities(events, opts):
    results = []
    for event in events:
        start = to_timestamp(event["commence_time"])
        live = start <= time.time()
        if live and not opts["live"]:
            continue

        for market in MARKETS:
            if market == "h2h":
                found = search_h2h(event, opts)
            else:
                found = search_lines(event, market, opts)

            for legs, flags in found:
                ret = combo_return(legs)
                if ret < MIN_RETURN:
                    continue
                leg_ids = [f"{q['book']}:{q['point']}" for q in legs]
                results.append(
                    {
                        "id": "|".join([event["id"], market, *leg_ids]),
                        "sport": event.get("sport_title", event["sport_key"]),
                        "sport_key": event["sport_key"],
                        "home": event.get("home_team"),
                        "away": event.get("away_team"),
                        "start": start,
                        "live": live,
                        "market": market,
                        "ret": ret,
                        "age": max((q["age"] for q in legs if q["age"] is not None), default=None),
                        "offshore": any(q["book"] in OFFSHORE for q in legs),
                        "legs": legs,
                        **flags,
                    }
                )
    return sorted(results, key=lambda r: r["ret"], reverse=True)


# The Odds API


def load_key():
    key = os.environ.get("ODDS_API_KEY", "").strip()
    if not key and KEY_FILE.exists():
        key = KEY_FILE.read_text().strip()
    return key


def require_key():
    key = load_key()
    if not key:
        raise ApiError("Add your API key first.")
    return key


def save_key(key):
    KEY_FILE.touch(mode=0o600)
    KEY_FILE.chmod(0o600)
    KEY_FILE.write_text(key + "\n")


def ssl_context():
    # Some Python installs on Mac have no certificates of their own.
    try:
        import certifi
    except ImportError:
        return ssl.create_default_context()
    return ssl.create_default_context(cafile=certifi.where())


def http_error(error):
    try:
        message = json.load(error).get("message")
    except (ValueError, AttributeError):
        message = None

    if error.code == 401:
        return ApiError(message or "The key was rejected or is out of credits.", stop_scan=True)
    if error.code == 429:
        return ApiError("Rate limited. Wait a few seconds and scan fewer sports.", stop_scan=True)
    return ApiError(message or f"The Odds API returned error {error.code}.")


def api_get(path, key, params=None):
    url = f"{API_URL}/v4/{path}"
    if params:
        url += "?" + urllib.parse.urlencode(params)
    # The key goes in a header so it stays out of URLs and logs.
    request = urllib.request.Request(url, headers={"x-api-key": key, "User-Agent": "arb-finder"})

    for attempt in range(3):
        try:
            with urllib.request.urlopen(request, timeout=20, context=ssl_context()) as response:
                credits = {
                    "remaining": response.headers.get("x-requests-remaining"),
                    "last": response.headers.get("x-requests-last"),
                }
                return json.load(response), credits
        except urllib.error.HTTPError as e:
            if e.code == 429 and attempt < 2:
                time.sleep(2 * (attempt + 1))
                continue
            raise http_error(e)
        except urllib.error.URLError as e:
            if isinstance(e.reason, ssl.SSLCertVerificationError):
                raise ApiError(
                    "Python can't verify the site's certificate. On a Mac, open "
                    "Applications > Python and run Install Certificates.command.",
                    stop_scan=True,
                )
            raise ApiError(f"Couldn't reach The Odds API: {e.reason}", stop_scan=True)
        except OSError:
            raise ApiError("The Odds API took too long to answer.")


def fetch_odds(key, sport, regions, markets):
    # US books quote American odds. Their decimal prices can come back rounded, which
    # makes thin arbs look better than they are.
    american = all(region.startswith("us") for region in regions)
    params = {
        "regions": ",".join(regions),
        "markets": ",".join(markets),
        "oddsFormat": "american" if american else "decimal",
        "includeLinks": "true",
        "includeBetLimits": "true",
    }
    events, credits = api_get(f"sports/{urllib.parse.quote(sport, safe='')}/odds", key, params)

    for event in events:
        event["fetched_at"] = time.time()
        if not american:
            continue
        for book in event.get("bookmakers", []):
            for market in book.get("markets", []):
                for outcome in market.get("outcomes", []):
                    if outcome.get("price"):
                        outcome["price"] = american_to_decimal(outcome["price"])
    return events, credits


# Sample data, so the page works without a key. The games and prices are made up.

BOOK_NAMES = {
    "draftkings": "DraftKings",
    "fanduel": "FanDuel",
    "betmgm": "BetMGM",
    "betrivers": "BetRivers",
    "bovada": "Bovada",
    "betus": "BetUS",
    "kalshi": "Kalshi",
}


def sample_event(sport_key, sport, home, away, hours, lines):
    """Each line is (book, market, age in seconds, home/over, away/under[, draw])."""
    now = datetime.now(timezone.utc)
    books = {}
    for book, market, age, *prices in lines:
        names = ["Over", "Under"] if market == "totals" else [home, away, "Draw"]
        outcomes = []
        for name, price in zip(names, prices):
            odds, point = price if isinstance(price, tuple) else (price, None)
            outcomes.append({"name": name, "price": american_to_decimal(odds), "point": point})
        updated = (now - timedelta(seconds=age)).isoformat()
        books.setdefault(book, []).append(
            {"key": market, "last_update": updated, "outcomes": outcomes}
        )
    return {
        "id": f"sample-{home}",
        "sport_key": sport_key,
        "sport_title": sport,
        "home_team": home,
        "away_team": away,
        "commence_time": (now + timedelta(hours=hours)).isoformat(),
        "fetched_at": now.timestamp(),
        "bookmakers": [
            {"key": key, "title": BOOK_NAMES[key], "markets": markets}
            for key, markets in books.items()
        ],
    }


def sample_events():
    nfl = [
        ("draftkings", "h2h", 35, 118, -138),
        ("fanduel", "h2h", 48, 104, -112),
        ("betmgm", "h2h", 52, 110, -130),
        ("draftkings", "spreads", 35, (-105, 2.5), (-115, -2.5)),
        ("fanduel", "spreads", 48, (102, 3.5), (-124, -3.5)),
        ("betmgm", "totals", 52, (-105, 44.5), (-115, 44.5)),
        ("betrivers", "totals", 40, (-118, 44.5), (107, 44.5)),
    ]
    nba = [
        ("draftkings", "spreads", 28, (-110, -4), (-110, 4)),
        ("fanduel", "spreads", 41, (108, -4), (-128, 4)),
        ("betrivers", "spreads", 37, (-122, -4), (101, 4)),
        ("betmgm", "h2h", 44, -175, 148),
        ("bovada", "h2h", 58, -155, 135),
        ("kalshi", "h2h", 12, -150, 145),
        ("draftkings", "totals", 28, (-108, 226.5), (-112, 226.5)),
        ("betmgm", "totals", 44, (-115, 226.5), (-105, 226.5)),
    ]
    epl = [
        ("draftkings", "h2h", 50, 165, 170, 235),
        ("fanduel", "h2h", 55, 155, 185, 260),
        ("betmgm", "h2h", 47, 172, 160, 240),
    ]
    mma = [
        ("betrivers", "h2h", 61, -165, 162),
        ("betus", "h2h", 44, -138, 118),
        ("fanduel", "h2h", 39, -152, 126),
    ]
    nhl = [
        ("draftkings", "h2h", 30, 145, -170),
        ("fanduel", "h2h", 44, 128, -142),
        ("betmgm", "h2h", 780, 190, -230),  # stale
    ]
    ncaab = [
        ("draftkings", "h2h", 25, 210, -260),
        ("betrivers", "h2h", 31, 150, -178),
    ]
    return [
        sample_event("americanfootball_nfl", "NFL", "Harbor City Gulls", "Fairmont Foxes", 21, nfl),
        sample_event("basketball_nba", "NBA", "Port Ellis Herons", "Pine Valley Stags", 5, nba),
        sample_event("soccer_epl", "EPL", "Riverton", "Castle Rovers", 40, epl),
        sample_event("mma_mixed_martial_arts", "MMA", "D. Okafor", "L. Brandt", 72, mma),
        sample_event("icehockey_nhl", "NHL", "Glacier Bay", "Summit", 7, nhl),
        sample_event("basketball_ncaab", "NCAAB", "Eastlake", "Marlow", -1, ncaab),  # in progress
    ]


# Web server

last_scan = {
    "events": sample_events(),
    "fetched_at": time.time(),
    "sample": True,
    "credits": None,
}


def handle_key(body):
    key = str(body.get("key", "")).strip()
    if not key.isalnum():
        raise ApiError("That doesn't look like an API key. It should be letters and numbers only.")
    api_get("sports", key)  # free, and fails if the key is bad
    save_key(key)
    os.environ.pop("ODDS_API_KEY", None)
    return {"ok": True}


def handle_sports(body):
    sports, _ = api_get("sports", require_key())
    return [
        {"key": s["key"], "title": s["title"], "group": s["group"]}
        for s in sports
        if s.get("active") and not s.get("has_outrights")
    ]


def handle_scan(body):
    global last_scan
    key = require_key()
    sports = body.get("sports", [])
    regions = [r for r in REGIONS if r in body.get("regions", [])]
    markets = [m for m in MARKETS if m in body.get("markets", [])]
    if not sports or not regions or not markets:
        raise ApiError("Pick at least one sport, one region and one bet type.")

    events, errors, credits = [], [], None
    for sport in sports:
        try:
            found, credits = fetch_odds(key, sport, regions, markets)
            events += found
        except ApiError as e:
            errors.append(f"{sport}: {e}")
            if e.stop_scan:
                break
        time.sleep(0.25)

    if credits is None:  # every sport failed
        raise ApiError(errors[0])
    last_scan = {
        "events": events,
        "fetched_at": time.time(),
        "sample": False,
        "credits": credits,
    }
    return {"errors": errors}


def handle_find(body):
    scan = last_scan
    opts = {
        "books": body.get("books", {}),
        "max_age": float(body.get("max_age") or 0),
        "exchange_fee": min(max(float(body.get("exchange_fee") or 0), 0), 50) / 100,
        "live": bool(body.get("live")),
    }

    books = {}
    for event in scan["events"]:
        for book in event.get("bookmakers", []):
            books[book["key"]] = book.get("title", book["key"])

    return {
        "opps": find_opportunities(scan["events"], opts),
        "books": [
            {
                "key": key,
                "title": title,
                "offshore": key in OFFSHORE,
                "enabled": book_enabled(key, opts["books"]),
            }
            for key, title in sorted(books.items(), key=lambda item: item[1].lower())
        ],
        "events": len(scan["events"]),
        "fetched_at": scan["fetched_at"],
        "sample": scan["sample"],
        "credits": scan["credits"],
        "has_key": bool(load_key()),
    }


ROUTES = {
    "/api/key": handle_key,
    "/api/sports": handle_sports,
    "/api/scan": handle_scan,
    "/api/find": handle_find,
}


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def send(self, status, body, content_type):
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def send_json(self, status, data):
        self.send(status, json.dumps(data).encode(), "application/json")

    def is_local(self):
        host = self.headers.get("Host", "").split(":")[0]
        return host in ("127.0.0.1", "localhost")

    def do_GET(self):
        if self.path == "/" and self.is_local():
            self.send(200, PAGE_FILE.read_bytes(), "text/html; charset=utf-8")
        else:
            self.send_json(404, {"error": "Not found"})

    def do_POST(self):
        route = ROUTES.get(self.path)
        # Other websites can't set this header, so they can't spend your credits.
        if not route or not self.is_local() or self.headers.get("X-Arb-Finder") != "1":
            self.send_json(404, {"error": "Not found"})
            return
        try:
            length = int(self.headers.get("Content-Length", 0))
            result = route(json.loads(self.rfile.read(length) or "{}"))
        except ApiError as e:
            self.send_json(400, {"error": str(e)})
        except Exception as e:
            self.send_json(500, {"error": f"{type(e).__name__}: {e}"})
        else:
            self.send_json(200, result)


def main():
    parser = argparse.ArgumentParser(description="Find sports betting arbitrage across books.")
    parser.add_argument("--port", type=int, default=8765)
    parser.add_argument("--no-browser", action="store_true", help="don't open the page")
    args = parser.parse_args()

    if not PAGE_FILE.exists():
        raise SystemExit("page.html is missing. Keep it in the same folder as arb_finder.py.")
    try:
        server = ThreadingHTTPServer(("127.0.0.1", args.port), Handler)
    except OSError:
        raise SystemExit(f"Port {args.port} is in use. Try --port {args.port + 1}.")

    url = f"http://127.0.0.1:{args.port}"
    print(f"Running at {url} (Control-C to stop)")
    if not args.no_browser:
        threading.Timer(0.5, webbrowser.open, [url]).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nStopped.")


if __name__ == "__main__":
    main()
