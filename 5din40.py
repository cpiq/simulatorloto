"""
Loto 5/40 — motor combinat reproductibil.

IMPORTANT:
Arhiva loto49.ro afisata pentru Loto 5/40 contine 6 numere extrase
din intervalul 1..40, deci generatorul produce bilete cu 5 numere,
iar analiza istorica foloseste toate cele 6 numere din fiecare extragere.

Metoda:
  - frecventa istorica si recenta
  - intarziere
  - afinitate din perechi frecvente
  - profil statistic: suma, maxim, impar/pare, low/high
  - tranzitii Markov intre formele extragerilor
  - diversificare intre bilete

ONEST:
Rezultatele loteriei sunt aleatoare. Acest script nu creste probabilitatea
matematica de castig; doar construieste variante coerente statistic.

REPRODUCTIBILITATE:
Pentru acelasi set de extrageri si acelasi seed, biletele sunt identice.
"""

import re
import time
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, pairwise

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
class Loto540Config:
    archive_urls: tuple = (
        "https://www.loto49.ro/arhiva-superloto.php",
    )

    request_timeout: int = 30
    sleep_between_requests: float = 1.0


    # Reproductibilitate
    seed: int = 540

    # Generare
    n_bilete: int = 4
    ticket_size: int = 5

    # Pool-uri
    pool_main: int = 14
    pool_extindere: int = 20
    extra_extindere: int = 1       # 5 -> 9 numere

    # Ferestre pentru componenta recenta
    recent_window: int = 104
    use_profile_filter: bool = True

    # Diversificare: cate numere comune maxim intre doua bilete
    max_overlap_between_tickets: int = 3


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
        "User-Agent": (
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
            "AppleWebKit/537.36 (KHTML, like Gecko) "
            "Chrome/122.0.0.0 Safari/537.36"
        ),
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "ro-RO,ro;q=0.9,en;q=0.7",
    })

    return session


def valid_draw(numbers):
    """Valideaza o extragere istorica: 6 numere unice din 1..40."""
    return (
        len(numbers) == 6
        and len(set(numbers)) == 6
        and all(1 <= n <= 40 for n in numbers)
    )


def parse_draws_from_text(text: str):
    """
    Parseaza linii de forma:
    2025-06-01 38 21 24 28 9 37
    """
    pattern = re.compile(
        r"(?<!\d)"
        r"(\d{4}-\d{1,2}-\d{1,2})"
        r"\s+(\d{1,2})\s+(\d{1,2})\s+(\d{1,2})"
        r"\s+(\d{1,2})\s+(\d{1,2})\s+(\d{1,2})"
        r"(?!\d)"
    )

    rows = []

    for m in pattern.findall(text):
        data_raw = m[0]
        numbers = list(map(int, m[1:]))

        if valid_draw(numbers):
            rows.append([data_raw] + numbers)

    return rows


def extract_draws_from_html(html: str):
    soup = BeautifulSoup(html, "html.parser")

    rows = parse_draws_from_text(soup.get_text("\n", strip=True))

    if not rows:
        rows = parse_draws_from_text(soup.get_text(" ", strip=True))

    return rows


def download_all_loto540_data(config: Loto540Config):
    session = build_session()
    all_rows = []

    print("Descarc si parsez arhiva Loto 5/40...")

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
                "n6": row[6],
            })

    if not all_rows:
        raise RuntimeError(
            "Nu s-a extras nicio extragere valida. "
            "Verifica structura paginii sau conexiunea la arhiva."
        )

    df = pd.DataFrame(all_rows)

    df["data_dt"] = pd.to_datetime(
        df["data"],
        format="%Y-%m-%d",
        errors="coerce"
    )

    df = df[df["data_dt"].notna()].copy()

    df = df.drop_duplicates(
        subset=["data", "n1", "n2", "n3", "n4", "n5", "n6"]
    )

    df = df.sort_values(["data_dt", "n1", "n2", "n3", "n4", "n5", "n6"])
    df = df.reset_index(drop=True)

    print(f"\nExtrageri unice Loto 5/40: {len(df)}")
    print(f"Perioada: {df['data_dt'].min().date()} - {df['data_dt'].max().date()}")

    return df


# ============================================================
# PROFIL EXTRAGERE
# ============================================================

def draw_profile(numbers):
    """
    Profil pentru o extragere istorica de 6 numere.
    Pentru biletele de 5 numere se aplica aceeasi functie.
    """
    nums = sorted(numbers)

    odd = sum(n % 2 == 1 for n in nums)
    even = len(nums) - odd

    low = sum(n <= 20 for n in nums)
    high = len(nums) - low

    total_sum = sum(nums)
    max_number = max(nums)

    if high - low >= 2:
        shape = "high-heavy"
    elif low - high >= 2:
        shape = "low-heavy"
    else:
        shape = "balanced"

    consecutive_pairs = sum(
        1 for a, b in pairwise(nums)
        if b - a == 1
    )

    return {
        "sum": total_sum,
        "max": max_number,
        "odd": odd,
        "even": even,
        "low": low,
        "high": high,
        "shape": shape,
        "consecutive_pairs": consecutive_pairs,
    }


def sum_bucket(total_sum):
    """
    Pragurile sunt calibrate pentru extrageri istorice cu 6 numere.
    """
    if total_sum < 90:
        return "<90"
    if total_sum <= 119:
        return "90-119"
    if total_sum <= 149:
        return "120-149"
    return ">=150"


def max_zone(max_number):
    if max_number <= 27:
        return "<=27"
    if max_number <= 34:
        return "28-34"
    return "35-40"


# ============================================================
# ANALIZOR
# ============================================================

class CombinedLoto540Analyzer:
    def __init__(self, df: pd.DataFrame, recent_window=104):
        self.df = df.sort_values("data_dt").reset_index(drop=True)
        self.draws = self.df[["n1", "n2", "n3", "n4", "n5", "n6"]].values.tolist()
        self.recent_window = min(recent_window, len(self.draws))

        self.frequency = {}
        self.recent_frequency = {}
        self.delay = {}
        self.score = {}

        self.pair_counts = Counter()
        self.transition = defaultdict(Counter)
        self.profile_stats = {}

    # --------------------------------------------------------
    # Frecventa
    # --------------------------------------------------------

    def compute_frequency(self):
        freq_all = Counter()
        freq_recent = Counter()

        for draw in self.draws:
            freq_all.update(draw)

        for draw in self.draws[-self.recent_window:]:
            freq_recent.update(draw)

        self.frequency = {n: freq_all.get(n, 0) for n in range(1, 41)}
        self.recent_frequency = {n: freq_recent.get(n, 0) for n in range(1, 41)}

    # --------------------------------------------------------
    # Intarziere
    # --------------------------------------------------------

    def compute_delay(self):
        total = len(self.draws)

        for n in range(1, 41):
            last_seen = None

            for i in range(total - 1, -1, -1):
                if n in self.draws[i]:
                    last_seen = i
                    break

            self.delay[n] = total if last_seen is None else total - 1 - last_seen

    # --------------------------------------------------------
    # Perechi
    # --------------------------------------------------------

    def compute_pairs(self):
        for draw in self.draws:
            for pair in combinations(sorted(draw), 2):
                self.pair_counts[pair] += 1

    # --------------------------------------------------------
    # Markov: forma extragerilor
    # --------------------------------------------------------

    def compute_transition(self):
        profiles = [draw_profile(draw) for draw in self.draws]

        for previous_profile, current_profile in pairwise(profiles):
            previous_shape = previous_profile["shape"]
            current_shape = current_profile["shape"]
            self.transition[previous_shape][current_shape] += 1

    # --------------------------------------------------------
    # Profil istoric
    # --------------------------------------------------------

    def compute_profile_stats(self):
        profiles = [draw_profile(draw) for draw in self.draws]

        sums = Counter(sum_bucket(p["sum"]) for p in profiles)
        maxes = Counter(max_zone(p["max"]) for p in profiles)
        shapes = Counter(p["shape"] for p in profiles)
        odd_even = Counter(f"{p['odd']}/{p['even']}" for p in profiles)
        consecutive = Counter(p["consecutive_pairs"] for p in profiles)

        total = len(profiles)

        self.profile_stats = {
            "sum": {k: v / total for k, v in sums.items()},
            "max": {k: v / total for k, v in maxes.items()},
            "shape": {k: v / total for k, v in shapes.items()},
            "ip": {k: v / total for k, v in odd_even.items()},
            "consecutive": {k: v / total for k, v in consecutive.items()},
        }

    # --------------------------------------------------------
    # Scor principal
    # --------------------------------------------------------

    def compute_score(
        self,
        w_frequency=0.25,
        w_recent_frequency=0.25,
        w_delay=0.25,
        w_pair=0.25,
    ):
        all_freq = np.array(
            [self.frequency[n] for n in range(1, 41)],
            dtype=float
        )

        recent_freq = np.array(
            [self.recent_frequency[n] for n in range(1, 41)],
            dtype=float
        )

        delays = np.array(
            [self.delay[n] for n in range(1, 41)],
            dtype=float
        )

        pair_affinity = np.zeros(40, dtype=float)

        for (a, b), count in self.pair_counts.items():
            pair_affinity[a - 1] += count
            pair_affinity[b - 1] += count

        def normalize(values):
            min_value = values.min()
            max_value = values.max()

            if max_value == min_value:
                return np.zeros_like(values)

            return (values - min_value) / (max_value - min_value)

        freq_norm = normalize(all_freq)
        recent_norm = normalize(recent_freq)
        delay_norm = normalize(delays)
        pair_norm = normalize(pair_affinity)

        for n in range(1, 41):
            self.score[n] = (
                w_frequency * freq_norm[n - 1]
                + w_recent_frequency * recent_norm[n - 1]
                + w_delay * delay_norm[n - 1]
                + w_pair * pair_norm[n - 1]
            )

    # --------------------------------------------------------
    # Fit
    # --------------------------------------------------------

    def fit(self):
        self.compute_frequency()
        self.compute_delay()
        self.compute_pairs()
        self.compute_transition()
        self.compute_profile_stats()
        self.compute_score()
        return self

    # --------------------------------------------------------
    # Profil tinta
    # --------------------------------------------------------

    @staticmethod
    def _top_value(distribution):
        return max(distribution.items(), key=lambda item: item[1])[0]

    def _target_profile(self):
        """
        Pentru generarea unui bilet de 5 numere, pastram conceptul
        de profil, dar permitem flexibilitate prin regula 2 din 4.
        """
        return {
            "sum": self._top_value(self.profile_stats["sum"]),
            "max": self._top_value(self.profile_stats["max"]),
            "shape": self._top_value(self.profile_stats["shape"]),
            "ip": self._top_value(self.profile_stats["ip"]),
        }

    def _plausible(self, ticket, target):
        profile = draw_profile(ticket)
        matches = 0

        # Pentru biletul de 5 numere, suma tinde natural sa fie mai mica
        # decat la extragerea cu 6 numere. Folosim doar forma, paritatea
        # si distributia low/high ca filtru principal.
        if profile["shape"] == target["shape"]:
            matches += 1

        if abs(profile["odd"] - profile["even"]) <= 1:
            matches += 1

        if profile["max"] >= 28:
            matches += 1

        if 55 <= profile["sum"] <= 130:
            matches += 1

        return matches >= 3

    # --------------------------------------------------------
    # Afinitate pentru bilet
    # --------------------------------------------------------

    def ticket_pair_score(self, ticket):
        pairs = list(combinations(sorted(ticket), 2))

        if not pairs:
            return 0.0

        values = [
            self.pair_counts.get(pair, 0)
            for pair in pairs
        ]

        return float(np.mean(values))

    # --------------------------------------------------------
    # Generare bilet
    # --------------------------------------------------------

    def generate_ticket(self, size=5, pool=14):
        ranked = sorted(
            self.score.items(),
            key=lambda item: item[1],
            reverse=True
        )[:pool]

        numbers = np.array([number for number, _ in ranked])
        weights = np.array([score for _, score in ranked], dtype=float)

        if weights.sum() == 0:
            weights = np.ones_like(weights) / len(weights)
        else:
            weights = weights / weights.sum()

        ticket = np.random.choice(
            numbers,
            size=size,
            replace=False,
            p=weights
        )

        return sorted(ticket.tolist())

    def is_diverse(self, candidate, existing_tickets, max_overlap=3):
        candidate_set = set(candidate)

        for ticket in existing_tickets:
            overlap = len(candidate_set.intersection(ticket))
            if overlap > max_overlap:
                return False

        return True

    def generate_tickets(
        self,
        count=12,
        size=5,
        pool=14,
        use_profile_filter=True,
        max_overlap=3,
    ):
        target = self._target_profile()

        ordered = []
        seen = set()

        attempts = 0
        max_attempts = count * 5000

        while len(ordered) < count and attempts < max_attempts:
            ticket = tuple(self.generate_ticket(size=size, pool=pool))
            attempts += 1

            if ticket in seen:
                continue

            if use_profile_filter and not self._plausible(ticket, target):
                continue

            if not self.is_diverse(ticket, ordered, max_overlap=max_overlap):
                continue

            seen.add(ticket)
            ordered.append(ticket)

        # Fallback: completeaza fara filtrare dura, daca este nevoie.
        while len(ordered) < count:
            ticket = tuple(self.generate_ticket(size=size, pool=pool))

            if ticket not in seen:
                seen.add(ticket)
                ordered.append(ticket)

        return target, [list(ticket) for ticket in ordered]

    # --------------------------------------------------------
    # Extindere 5 -> 9
    # --------------------------------------------------------

    def extend_to_9(self, ticket_5, pool=20, extra=4):
        ranked = sorted(
            self.score.items(),
            key=lambda item: item[1],
            reverse=True
        )[:pool]

        existing = set(ticket_5)

        available_numbers = np.array([
            number for number, _ in ranked
            if number not in existing
        ])

        weights = np.array([
            score for number, score in ranked
            if number not in existing
        ], dtype=float)

        if weights.sum() == 0:
            weights = np.ones_like(weights) / len(weights)
        else:
            weights = weights / weights.sum()

        extra_numbers = np.random.choice(
            available_numbers,
            size=extra,
            replace=False,
            p=weights
        )

        return sorted(existing.union(extra_numbers.tolist()))

    # --------------------------------------------------------
    # Raport
    # --------------------------------------------------------

    def report(self):
        print("\n=== TOP 15 NUMERE LOTO 5/40 ===")

        ranked = sorted(
            self.score.items(),
            key=lambda item: item[1],
            reverse=True
        )[:15]

        for number, score in ranked:
            print(
                f"{number:2d} | "
                f"scor={score:.4f} | "
                f"freq_total={self.frequency[number]:3d} | "
                f"freq_recent={self.recent_frequency[number]:2d} | "
                f"delay={self.delay[number]:3d}"
            )

        print("\n=== TOP 12 PERECHI ISTORICE ===")

        for (a, b), count in self.pair_counts.most_common(12):
            print(f"{a:2d}-{b:2d} | aparitii={count}")

        print("\n=== PROFIL ISTORIC DOMINANT ===")

        target = self._target_profile()

        print(
            f"Suma extragerii: {target['sum']} "
            f"({self.profile_stats['sum'][target['sum']] * 100:.1f}%)"
        )

        print(
            f"Zona maximului:  {target['max']} "
            f"({self.profile_stats['max'][target['max']] * 100:.1f}%)"
        )

        print(
            f"Forma:           {target['shape']} "
            f"({self.profile_stats['shape'][target['shape']] * 100:.1f}%)"
        )

        print(
            f"I/P:             {target['ip']} "
            f"({self.profile_stats['ip'][target['ip']] * 100:.1f}%)"
        )


# ============================================================
# MAIN
# ============================================================

if __name__ == "__main__":
    config = Loto540Config()

    # Seed fix: aceleasi date -> aceleasi rezultate
    np.random.seed(config.seed)

    df = download_all_loto540_data(config)

    # Salveaza toate extragerile curate
    #df.to_csv("loto_5_40_extrageri.csv", index=False)

    analyzer = CombinedLoto540Analyzer(
        df=df,
        recent_window=config.recent_window
    ).fit()

    analyzer.report()

    print(
        f"\n=== {config.n_bilete} BILETE LOTO 5/40 "
        f"(seed fix {config.seed}) ==="
    )

    target, tickets_5 = analyzer.generate_tickets(
        count=config.n_bilete,
        size=config.ticket_size,
        pool=config.pool_main,
        use_profile_filter=config.use_profile_filter,
        max_overlap=config.max_overlap_between_tickets,
    )

    output_rows = []

    for index, ticket in enumerate(tickets_5, start=1):
        profile = draw_profile(ticket)
        pair_score = analyzer.ticket_pair_score(ticket)

        print(
            f"Bilet {index:2d}: {ticket} | "
            f"suma={profile['sum']:3d} | "
            f"I/P={profile['odd']}/{profile['even']} | "
            f"forma={profile['shape']} | "
            f"pair_score={pair_score:.2f}"
        )

        output_rows.append({
            "bilet": index,
            "n1": ticket[0],
            "n2": ticket[1],
            "n3": ticket[2],
            "n4": ticket[3],
            "n5": ticket[4],
            "suma": profile["sum"],
            "impare": profile["odd"],
            "pare": profile["even"],
            "forma": profile["shape"],
            "pair_score": round(pair_score, 2),
        })

    print("\n=== EXTINDERE 5 -> 9 NUMERE ===")

    for index, ticket_5 in enumerate(tickets_5, start=1):
        ticket_9 = analyzer.extend_to_9(
            ticket_5,
            pool=config.pool_extindere,
            extra=config.extra_extindere,
        )

        print(f"Bilet 9/{index:2d}: {ticket_9}")

        output_rows[index - 1]["extindere_9_numere"] = " ".join(
            map(str, ticket_9)
        )

    #pd.DataFrame(output_rows).to_csv(
     #   "loto_5_40_bilete_generate.csv",
     #   index=False
   # )

