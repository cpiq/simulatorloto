"""
Joker — motor combinat reproductibil, adaptat pentru 5/45 + Joker 1/20.

Metoda combina:
  - frecventa
  - intarziere
  - scoring combinat
  - perechi frecvente pentru cele 5 numere principale
  - profil statistic al extragerii
  - model separat pentru numarul Joker

REPRODUCTIBILITATE: seed fix.
ONEST: jocul ramane aleator; scriptul doar produce variante plauzibile statistic.
"""

import itertools
import re
import time
from collections import Counter, defaultdict
from dataclasses import dataclass

import numpy as np
import pandas as pd
import requests
from bs4 import BeautifulSoup
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry

# ============================================================
# CONFIG
# ============================================================

@dataclass
class JokerConfig:
    archive_urls: tuple = (
        "https://www.loto49.ro/arhiva-joker-2000-2005.php",
        "https://www.loto49.ro/arhiva-joker-2006-2010.php",
        "https://www.loto49.ro/arhiva-joker-2011-2015.php",
        "https://www.loto49.ro/arhiva-joker.php",
    )
    request_timeout: int = 30
    sleep_between_requests: float = 1.0

    seed: int = 649
    n_bilete: int = 2
    pool_main: int = 12
    pool_main_extindere: int = 18
    extra_main: int = 1          # pentru extindere 5 -> 9
    pool_joker: int = 8
    use_profile_filter: int = 1


# ============================================================
# HTTP + PARSARE
# ============================================================

def build_session():
    session = requests.Session()
    retry = Retry(
        total=5,
        connect=5,
        read=5,
        backoff_factor=2,
        status_forcelist=[429, 500, 502, 503, 504],
        allowed_methods=["GET", "HEAD"],
    )
    adapter = HTTPAdapter(max_retries=retry)
    session.mount("http://", adapter)
    session.mount("https://", adapter)
    session.headers.update({
        "User-Agent": ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                       "AppleWebKit/537.36 (KHTML, like Gecko) "
                       "Chrome/122.0.0.0 Safari/537.36"),
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "ro-RO,ro;q=0.9,en;q=0.7",
    })
    return session


def valid_main_draw(numbers):
    return len(numbers) == 5 and len(set(numbers)) == 5 and all(1 <= n <= 45 for n in numbers)


def valid_joker(j):
    return 1 <= j <= 20


def parse_draws_from_text(text: str):
    text = text.replace("+", " ")
    pattern = re.compile(
        r"(?<!\d)(\d{4}-\d{2}-\d{2})"
        r"\s+(\d{1,2})\s+(\d{1,2})\s+(\d{1,2})"
        r"\s+(\d{1,2})\s+(\d{1,2})\s+(\d{1,2})(?!\d)"
    )
    rows = []
    for m in pattern.findall(text):
        main_nums = list(map(int, m[1:6]))
        joker = int(m[6])
        if valid_main_draw(main_nums) and valid_joker(joker):
            rows.append([m[0]] + main_nums + [joker])
    return rows


def extract_draws_from_html(html: str):
    soup = BeautifulSoup(html, "html.parser")
    rows = parse_draws_from_text(soup.get_text("\n", strip=True))
    if not rows:
        rows = parse_draws_from_text(soup.get_text(" ", strip=True))
    return rows


def download_all_joker_data(config: JokerConfig):
    session = build_session()
    all_rows = []
    print("Descarc si parsez arhivele Joker...")

    for idx, url in enumerate(config.archive_urls, start=1):
        print(f"[{idx}/{len(config.archive_urls)}] {url}")
        time.sleep(config.sleep_between_requests)
        try:
            response = session.get(url, timeout=config.request_timeout)
            response.raise_for_status()
            rows = extract_draws_from_html(response.text)
        except requests.RequestException as e:
            print(f"  -> EROARE: {e}")
            rows = []

        print(f"  -> extrase: {len(rows)}")
        for row in rows:
            all_rows.append({
                "data": row[0],
                "n1": row[1],
                "n2": row[2],
                "n3": row[3],
                "n4": row[4],
                "n5": row[5],
                "joker": row[6],
            })

    if not all_rows:
        raise Exception("Nu s-a extras nicio extragere valida Joker.")  # noqa: TRY002

    df = pd.DataFrame(all_rows)
    df["data_dt"] = pd.to_datetime(df["data"], format="%Y-%m-%d", errors="coerce")
    df = df[df["data_dt"].notna()]
    df = df.drop_duplicates(subset=["data", "n1", "n2", "n3", "n4", "n5", "joker"])
    df = df.sort_values("data_dt").reset_index(drop=True)

    print(f"\nExtrageri unice Joker: {len(df)}")
    return df


# ============================================================
# PROFIL EXTRAGERE
# ============================================================

def draw_profile(numbers):
    nums = sorted(numbers)
    odd = sum(1 for n in nums if n % 2 == 1)
    even = 5 - odd
    s = sum(nums)
    mx = max(nums)
    low = sum(1 for n in nums if n <= 22)
    high = 5 - low

    if high - low >= 2:
        shape = "high-heavy"
    elif low - high >= 2:
        shape = "low-heavy"
    else:
        shape = "balanced"

    return {
        "sum": s,
        "max": mx,
        "odd": odd,
        "even": even,
        "shape": shape
    }


def sum_bucket(s):
    if s < 80:
        return "<80"
    if s <= 109:
        return "80-109"
    if s <= 139:
        return "110-139"
    return ">=140"


def max_zone(mx):
    if mx <= 30:
        return "<=30"
    if mx <= 38:
        return "31-38"
    return "39-45"


# ============================================================
# ANALIZOR COMBINAT JOKER
# ============================================================

class CombinedJokerAnalyzer:
    def __init__(self, df: pd.DataFrame):
        self.df = df.sort_values("data_dt").reset_index(drop=True)
        self.draws = self.df[["n1", "n2", "n3", "n4", "n5"]].values.tolist()
        self.jokers = self.df["joker"].tolist()

        self.frequency = {}
        self.delay = {}
        self.score = {}

        self.j_frequency = {}
        self.j_delay = {}
        self.j_score = {}

        self.pair_counts = Counter()
        self.transition = defaultdict(Counter)
        self.profile_stats = {}

    # ---------------- main numbers 1..45 ----------------

    def compute_frequency(self):
        freq = Counter()
        for d in self.draws:
            freq.update(d)
        self.frequency = {n: freq.get(n, 0) for n in range(1, 46)}

    def compute_delay(self):
        total = len(self.draws)
        for n in range(1, 46):
            last = None
            for i in range(total - 1, -1, -1):
                if n in self.draws[i]:
                    last = i
                    break
            self.delay[n] = total if last is None else total - 1 - last

    def compute_pairs(self):
        for d in self.draws:
            ds = sorted(d)
            for i in range(len(ds)):
                for j in range(i + 1, len(ds)):
                    self.pair_counts[(ds[i], ds[j])] += 1

    def compute_transition(self):
        profiles = [draw_profile(d) for d in self.draws]
        for a, b in itertools.pairwise(profiles):
            self.transition[a["shape"]][b["shape"]] += 1

    def compute_profile_stats(self):
        profiles = [draw_profile(d) for d in self.draws]
        sums = Counter(sum_bucket(p["sum"]) for p in profiles)
        maxes = Counter(max_zone(p["max"]) for p in profiles)
        shapes = Counter(p["shape"] for p in profiles)
        ip = Counter(f'{p["odd"]}/{p["even"]}' for p in profiles)
        n = len(profiles)

        self.profile_stats = {
            "sum": {k: v / n for k, v in sums.items()},
            "max": {k: v / n for k, v in maxes.items()},
            "shape": {k: v / n for k, v in shapes.items()},
            "ip": {k: v / n for k, v in ip.items()},
        }

    def compute_score(self, w_freq=0.4, w_delay=0.3, w_pair=0.3):
        f = np.array([self.frequency[n] for n in range(1, 46)], float)
        d = np.array([self.delay[n] for n in range(1, 46)], float)
        pair_aff = np.zeros(45)

        for (a, b), c in self.pair_counts.items():
            pair_aff[a - 1] += c
            pair_aff[b - 1] += c

        def norm(x):
            return np.zeros_like(x) if x.max() == x.min() else (x - x.min()) / (x.max() - x.min())

        fn, dn, pn = norm(f), norm(d), norm(pair_aff)

        for n in range(1, 46):
            self.score[n] = w_freq * fn[n - 1] + w_delay * dn[n - 1] + w_pair * pn[n - 1]

    # ---------------- joker number 1..20 ----------------

    def compute_joker_frequency(self):
        freq = Counter(self.jokers)
        self.j_frequency = {n: freq.get(n, 0) for n in range(1, 21)}

    def compute_joker_delay(self):
        total = len(self.jokers)
        for n in range(1, 21):
            last = None
            for i in range(total - 1, -1, -1):
                if self.jokers[i] == n:
                    last = i
                    break
            self.j_delay[n] = total if last is None else total - 1 - last

    def compute_joker_score(self, w_freq=0.55, w_delay=0.45):
        f = np.array([self.j_frequency[n] for n in range(1, 21)], float)
        d = np.array([self.j_delay[n] for n in range(1, 21)], float)

        def norm(x):
            return np.zeros_like(x) if x.max() == x.min() else (x - x.min()) / (x.max() - x.min())

        fn, dn = norm(f), norm(d)

        for n in range(1, 21):
            self.j_score[n] = w_freq * fn[n - 1] + w_delay * dn[n - 1]

    # ---------------- orchestration ----------------

    def fit(self):
        self.compute_frequency()
        self.compute_delay()
        self.compute_pairs()
        self.compute_transition()
        self.compute_profile_stats()
        self.compute_score()

        self.compute_joker_frequency()
        self.compute_joker_delay()
        self.compute_joker_score()
        return self

    def _target_profile(self):
        def top(d):
            return max(d.items(), key=lambda kv: kv[1])[0]
        return {
            "sum": top(self.profile_stats["sum"]),
            "max": top(self.profile_stats["max"]),
            "shape": top(self.profile_stats["shape"]),
            "ip": top(self.profile_stats["ip"]),
        }

    def _plausible(self, ticket, target):
        p = draw_profile(ticket)
        ok = 0
        if sum_bucket(p["sum"]) == target["sum"]:
            ok += 1
        if max_zone(p["max"]) == target["max"]:
            ok += 1
        if p["shape"] == target["shape"]:
            ok += 1
        if f'{p["odd"]}/{p["even"]}' == target["ip"]:
            ok += 1
        return ok >= 2

    def generate_main_ticket(self, size=5, pool=12):
        ranked = sorted(self.score.items(), key=lambda x: x[1], reverse=True)[:pool]
        nums = np.array([n for n, _ in ranked])
        w = np.array([s for _, s in ranked], float)
        w = np.ones_like(w) / len(w) if w.sum() == 0 else w / w.sum()
        return sorted(np.random.choice(nums, size, replace=False, p=w).tolist())

    def generate_joker_number(self, pool=8):
        ranked = sorted(self.j_score.items(), key=lambda x: x[1], reverse=True)[:pool]
        nums = np.array([n for n, _ in ranked])
        w = np.array([s for _, s in ranked], float)
        w = np.ones_like(w) / len(w) if w.sum() == 0 else w / w.sum()
        return int(np.random.choice(nums, 1, replace=False, p=w)[0])

    def generate_tickets(self, count=12, size=5, pool_main=12, pool_joker=8, use_profile_filter=True):
        target = self._target_profile()
        attempts, max_attempts = 0, count * 3000
        ordered = []
        seen = set()

        while len(ordered) < count and attempts < max_attempts:
            main_t = tuple(self.generate_main_ticket(size=size, pool=pool_main))
            attempts += 1

            if use_profile_filter and not self._plausible(main_t, target):
                continue

            joker_n = self.generate_joker_number(pool=pool_joker)
            full_t = (main_t, joker_n)
            key = tuple(main_t) + (joker_n,)

            if key not in seen:
                seen.add(key)
                ordered.append(full_t)

        while len(ordered) < count:
            main_t = tuple(self.generate_main_ticket(size=size, pool=pool_main))
            joker_n = self.generate_joker_number(pool=pool_joker)
            key = tuple(main_t) + (joker_n,)
            if key not in seen:
                seen.add(key)
                ordered.append((main_t, joker_n))

        return target, ordered

    def extend_main_to_9(self, ticket_5, pool=18, extra=4):
        ranked = sorted(self.score.items(), key=lambda x: x[1], reverse=True)[:pool]
        existing = set(ticket_5)
        nums = np.array([n for n, _ in ranked if n not in existing])
        w = np.array([s for n, s in ranked if n not in existing], float)
        w = np.ones_like(w) / len(w) if w.sum() == 0 else w / w.sum()
        extra_nums = np.random.choice(nums, extra, replace=False, p=w)
        return sorted(existing.union(extra_nums.tolist()))

    def report(self):
        print("\n=== TOP 12 NUMERE PRINCIPALE (1..45) ===")
        for n, s in sorted(self.score.items(), key=lambda x: -x[1])[:12]:
            print(f"{n:2d} | scor={s:.4f} | freq={self.frequency[n]} | delay={self.delay[n]}")

        print("\n=== TOP 8 PERECHI ===")
        for (a, b), c in self.pair_counts.most_common(8):
            print(f"{a:2d}-{b:2d} | aparitii={c}")

        print("\n=== TOP 8 NUMERE JOKER (1..20) ===")
        for n, s in sorted(self.j_score.items(), key=lambda x: -x[1])[:8]:
            print(f"{n:2d} | scor={s:.4f} | freq={self.j_frequency[n]} | delay={self.j_delay[n]}")

        print("\n=== PROFIL PROBABIL PENTRU CELE 5 NUMERE ===")
        t = self._target_profile()
        print(f"Suma probabila:    {t['sum']}  ({self.profile_stats['sum'][t['sum']]*100:.1f}%)")
        print(f"Zona maxim:        {t['max']}  ({self.profile_stats['max'][t['max']]*100:.1f}%)")
        print(f"Forma:             {t['shape']}  ({self.profile_stats['shape'][t['shape']]*100:.1f}%)")
        print(f"I/P (impare/pare): {t['ip']}  ({self.profile_stats['ip'][t['ip']]*100:.1f}%)")


# ============================================================
# MAIN
# ============================================================

if __name__ == "__main__":
    config = JokerConfig()

    np.random.seed(config.seed)

    df = download_all_joker_data(config)
   # df.to_csv("joker_extrageri.csv", index=False)

    analyzer = CombinedJokerAnalyzer(df).fit()
    analyzer.report()

    print(f"\n=== {config.n_bilete} BILETE JOKER (seed fix {config.seed}) ===")
    target, tickets = analyzer.generate_tickets(
        count=config.n_bilete,
        size=5,
        pool_main=config.pool_main,
        pool_joker=config.pool_joker,
        use_profile_filter=bool(config.use_profile_filter),
    )

    for i, (main_nums, joker_n) in enumerate(tickets, 1):
        p = draw_profile(main_nums)
        print(
            f"Bilet {i:2d}: {list(main_nums)} + Joker {joker_n:2d} "
            f"| suma={p['sum']} I/P={p['odd']}/{p['even']} forma={p['shape']}"
        )

    print("\n=== EXTINDERE 5 -> 9 NUMERE PRINCIPALE ===")
    for i, (main_nums, joker_n) in enumerate(tickets, 1):
        t9 = analyzer.extend_main_to_9(main_nums, pool=config.pool_main_extindere, extra=config.extra_main)
        print(f"Bilet extins {i:2d}: {t9} + Joker {joker_n:2d}")
