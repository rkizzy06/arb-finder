# Arb Finder

Finds sports betting arbitrage across sportsbooks using live prices from [The Odds API](https://the-odds-api.com/). It runs a local web page for filtering results and sizing stakes. There are no packages to install.

## Run it

Requires Python 3.9 or later.

```bash
python3 arb_finder.py
```

The page opens at `http://127.0.0.1:8765` with sample data. To scan live prices, paste an API key into the page. The key is saved to `API_KEY.txt`, which git ignores. You can also set it as an environment variable:

```bash
export ODDS_API_KEY=your_key_here
```

| Option | What it does |
|---|---|
| `--port 9000` | Use a different port |
| `--no-browser` | Don't open the page automatically |

## Features

- Filters by minimum and maximum return, without using more API credits
- Covers moneylines (2-way and 3-way), spreads, totals and middles
- Sizes stakes for an equal payout, with rounding, and resizes the other legs when one is changed
- Lets you choose which books count, with offshore books off by default
- Skips old prices and games in progress by default
- Shows the most a scan can cost in credits before it runs

## Files

- `arb_finder.py` fetches odds, finds arbs and runs the local server
- `page.html` is the page it serves

## How it works

Each outcome's decimal price `d` implies a probability of `1/d`. Taking the best price for each outcome across books, an arbitrage exists when those probabilities sum to less than 1:

```
S = 1/d1 + 1/d2 + ... + 1/dn

return on total stake = 1/S - 1
stake on outcome i    = total / (di * S)
```

Staking this way pays `total / S` whichever outcome wins.

For spreads and totals, two bets are paired only if together they cover every result. If the lines differ in your favor, such as -2.5 at one book and +3.5 at another, the pair is a middle and both bets can win.

### False positives it removes

- **Missing draws.** 2-way and 3-way moneylines are never combined, and soccer without a draw price is skipped.
- **Stale prices.** Suspended markets can stay in the feed with an old timestamp, so prices older than 3 minutes are dropped. The limit is adjustable.
- **One-book arbs.** Every result uses at least two books.

## Limits

- Returns are calculated from prices at scan time. Prices can move or bets can be refused before every leg is placed.
- On whole-number spreads and totals, a result exactly on the line refunds both bets, so the return is about zero.
- Books can settle draws, retirements and shortened games differently.
- Kalshi prices use the standard taker fee formula, and some of its markets charge differently. Other exchanges use one adjustable fee on winnings. Both assume the feed's prices exclude fees.

For research and education. Check the rules and laws that apply where you live.
