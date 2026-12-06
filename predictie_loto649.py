"""Loto 6/49 - predictie v4-target5, fisier unic pentru VSCode.

Python 3.10+; numai biblioteca standard. Ruleaza: python perplexitymix3.py
Implicit: 2 bilete x 3 variante de cate 6 numere, fara extra.
Tinta: minimum 5 potriviri pe aceeasi varianta. Nu exista castig garantat.
Modul auto activeaza ponderile numai cand trec validarea cronologica.
Modul recent este experimental; estimarea modelului nu demonstreaza un avantaj.
Exemple:
  python perplexitymix3.py --selection recent --history-window 100 --frequency-weight 0.1
  python perplexitymix3.py --history-json istoric.json --backtest 400
HTML-ul arhivelor este doar citit pentru extrageri; scriptul nu creeaza site-uri.
"""
from __future__ import annotations

import argparse
import base64
import calendar
import hashlib
import itertools
import json
import math
import re
import sys
import time
import ssl
import unicodedata
import urllib.error
import urllib.request
import zlib
from collections import Counter
from dataclasses import dataclass
from datetime import date, datetime, timedelta, timezone
from pathlib import Path
from zoneinfo import ZoneInfo


# BEGIN bundled archive parser
"""Strict, dependency-free parsing and normalization of Loto 6/49 archives.

Source URL (when supplied), game heading and six-ball column header must agree.
Date cells also delimit source rows whose <tr> tags are missing. Exact duplicate
rows are removed; different supplementary draws on the same date are preserved.
"""
from html import unescape
from urllib.parse import parse_qsl, urlencode, urlparse, urlunparse

ARCHIVE_URLS_649 = (
    "https://www.loto49.ro/arhiva-loto49-1993-2000.php",
    "https://www.loto49.ro/arhiva-loto49-2001-2005.php",
    "https://www.loto49.ro/arhiva-loto49-2006-2010.php",
    "https://www.loto49.ro/arhiva-loto49-2011-2015.php",
    "https://www.loto49.ro/arhiva-loto-6-49-din-perioada-2016-2019.php",
    "https://www.loto49.ro/arhiva-loto-6-49-din-perioada-2020-2023.php",
    "https://www.loto49.ro/arhiva-loto49.php",
)


class LotoDataExtractionError(RuntimeError):
    pass


def valid_draw(numbers):
    return (isinstance(numbers, (list, tuple)) and len(numbers) == 6
            and all(type(number) is int and 1 <= number <= 49 for number in numbers)
            and len(set(numbers)) == 6)


def _normalize_date(value):
    """The source also writes dates such as 2020-03-1; return ISO or None."""
    if not isinstance(value, str):
        return None
    match = re.fullmatch(r"([0-9]{4})-([0-9]{1,2})-([0-9]{1,2})", value)
    if not match:
        return None
    try:
        return date(*(int(part) for part in match.groups())).isoformat()
    except ValueError:
        return None


def _has_other_game(draw):
    if any("joker" in str(key).lower() for key in draw):
        return True
    for key in ("game", "game_key", "gameKey", "lottery", "lottery_game"):
        if key in draw:
            marker = re.sub(r"[^a-z0-9]", "", str(draw[key]).lower())
            if marker not in {"649", "loto649", "6din49", "loto6din49"}:
                return True
    return False


def normalize_draws(draws):
    """Validate, normalize and deduplicate exact draws; retain special draws."""
    unique = {}
    today = bucharest_today()
    for draw in draws:
        if not isinstance(draw, dict) or _has_other_game(draw):
            raise LotoDataExtractionError("Istoricul trebuie sa contina numai extrageri Loto 6/49, separate de Joker.")
        day = _normalize_date(draw.get("date"))
        if day is None:
            raise LotoDataExtractionError("Data invalida in istoric.")
        if not valid_draw(draw.get("numbers")):
            raise LotoDataExtractionError("Extragere invalida in istoric.")
        if day > today:
            raise LotoDataExtractionError("Arhiva contine date viitoare invalide.")
        numbers = sorted(draw["numbers"])
        # Match the Site's lexicographic number-string tie break on the same day.
        unique[(day, ",".join(map(str, numbers)))] = {"date": day, "numbers": numbers}
    return [unique[key] for key in sorted(unique)]


def _decode_cell(html):
    return re.sub(r"\s+", " ", unescape(re.sub(r"<[^>]+>", " ", html))).strip()


def _heading_game(html):
    text = _decode_cell(html).lower()
    games = [game for pattern, game in (
        (r"\b(?:loto\s*)?6\s*(?:/|din|-)\s*49\b", "649"),
        (r"\b(?:loto\s*)?5\s*(?:/|din|-)\s*40\b", "540"),
        (r"\bjoker\b", "joker"),
    ) if re.search(pattern, text)]
    return games[0] if len(games) == 1 else None


def _is_expected_source(source_url):
    try:
        def location(url):
            parsed = urlparse(url)
            default_port = 443 if parsed.scheme.lower() == "https" else 80
            return parsed.scheme.lower(), parsed.hostname, parsed.port or default_port, parsed.path
        return location(source_url) in {location(url) for url in ARCHIVE_URLS_649}
    except (TypeError, ValueError, AttributeError):
        return False


def _header_game(cells, game):
    if len(cells) != 7 or not re.match(r"data (?:tragerii|extragerii)", cells[0], re.IGNORECASE):
        return None
    labels = [re.sub(r"[^a-z0-9]", "", cell.lower()) for cell in cells[1:]]

    def numbered(count):
        return all(label in {f"nr{index}", f"n{index}"}
                   for index, label in enumerate(labels[:count], 1))

    if numbered(5) and labels[5] in {"j", "joker"}:
        return "joker"
    if numbered(6) and game in {"649", "540"}:
        return game
    return None


def _table_rows(html):
    """Respect existing rows; dates also delimit consecutive orphan cells."""
    rows, cells, markup = [], [], ""
    tokens = re.finditer(r"</?tr\b[^>]*>|<t([dh])\b[^>]*>([\s\S]*?)</t\1\s*>", html, re.IGNORECASE)
    for token in tokens:
        if re.match(r"</?tr\b", token[0], re.IGNORECASE):
            if cells:
                rows.append((cells, markup))
            cells, markup = [], token[0]
        else:
            text = _decode_cell(token[2])
            # A date cannot replace a missing ball from the previous draw.
            if _normalize_date(text) and cells:
                rows.append((cells, markup))
                cells, markup = [], ""
            cells.append(text)
            markup += token[0]
    if cells:
        rows.append((cells, markup))
    return rows


def extract_draws_from_html(html, source_url=None):
    """Read identified 6/49 tables; validate a final response URL if supplied.

    Without a URL, a 6/49 heading/caption and six-ball header are still required.
    Missing row tags and unpadded dates are supported without borrowing cells
    from a subsequent row or importing any Joker ball as a sixth main number.
    """
    if source_url is not None and not _is_expected_source(source_url):
        return []
    content = re.sub(r"<!--[\s\S]*?-->", "", html)
    content = re.sub(r"<(script|style)\b[^>]*>[\s\S]*?</\1\s*>", "", content, flags=re.IGNORECASE)
    sections = re.finditer(
        r"<h[1-6]\b[^>]*>[\s\S]*?</h[1-6]\s*>|<table\b[^>]*>[\s\S]*?</table\s*>",
        content, re.IGNORECASE)
    rows, seen, heading = [], set(), None
    for section in sections:
        text = section[0]
        if re.match(r"<h", text, re.IGNORECASE):
            heading = _heading_game(text)
            continue
        if len(re.findall(r"<table\b", text, re.IGNORECASE)) != 1:
            continue
        caption = re.search(r"<caption\b[^>]*>([\s\S]*?)</caption\s*>", text, re.IGNORECASE)
        game = _heading_game(caption[1]) if caption else heading
        if game != "649":
            continue
        columns_game = None
        for cells, markup in _table_rows(text):
            day = _normalize_date(cells[0])
            if day is None:
                if re.match(r"data (?:tragerii|extragerii)", cells[0], re.IGNORECASE):
                    columns_game = _header_game(cells, game)
                continue
            if columns_game != "649" or len(cells) != 7:
                continue
            if re.search(r"\bjoker\b|data-game\s*=\s*[\"']?joker", markup, re.IGNORECASE):
                continue
            if not all(re.fullmatch(r"[0-9]{1,2}", value) for value in cells[1:]):
                continue
            numbers = sorted(map(int, cells[1:]))
            key = day, tuple(numbers)
            if valid_draw(numbers) and key not in seen:
                seen.add(key)
                rows.append({"date": day, "numbers": numbers})
    return rows


def archive_request_url(url, cache_buster):
    """Refresh the current archive; closed historical pages remain cacheable."""
    if not _is_expected_source(url):
        raise LotoDataExtractionError("Sursa arhivei Loto 6/49 nu este permisa.")
    parsed = urlparse(url)
    if parsed.path == "/arhiva-loto49.php":
        query = [(key, value) for key, value in parse_qsl(parsed.query, keep_blank_values=True)
                 if key != "_history_refresh"]
        query.append(("_history_refresh", str(cache_buster)))
        parsed = parsed._replace(query=urlencode(query))
    return urlunparse(parsed)
# END bundled archive parser

ENGINE_VERSION = "649-coverage-v2"
GENERATION_MODE = "uniform_coverage"
EVALUATION_VERSION = "649-evaluation-v2"
P_NUMBER, P_PAIR, PRIOR_DRAWS, MAX_SHARED = 6 / 49, 30 / (49 * 48), 400, 2
MASK = 0xFFFFFFFF
UNIVERSE = list(range(1, 50))


@dataclass
class LotoConfig:
    archive_urls: tuple = ARCHIVE_URLS_649
    request_timeout: int = 30
    sleep_between_requests: float = 1.0
    seed: int = 649
    n_bilete: int = 6
    extra_9: int = 0  # implicit fara extra: exact 6 variante simple


# Certificate publice CA Mozilla, certifi 2026.10.19, MPL-2.0.
# https://github.com/certifi/python-certifi ; verificarea HTTPS ramane activa.
_CA_BUNDLE_SHA256 = "50f79f98dac192b20dbf73f35c56f0b0c557ab267ff5199d1117cc1180b70785"

_CA_BUNDLE_BASE64 = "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"

def context_https():
    certificate = zlib.decompress(base64.b64decode(_CA_BUNDLE_BASE64))
    if hashlib.sha256(certificate).hexdigest() != _CA_BUNDLE_SHA256:
        raise ValueError("Setul de certificate HTTPS inclus nu este valid.")
    context = ssl.create_default_context()
    context.load_verify_locations(cadata=certificate.decode("ascii"))
    # Verificarea lantului de certificate si a numelui serverului ramane activa.
    return context

def bucharest_today():
    """ZoneInfo when available; EU DST fallback also works on bare Windows."""
    now = datetime.now(timezone.utc)
    try:
        from zoneinfo import ZoneInfo
        return now.astimezone(ZoneInfo("Europe/Bucharest")).date().isoformat()
    except (ImportError, KeyError):
        def last_sunday(month):
            last = date(now.year, month, calendar.monthrange(now.year, month)[1])
            return last - timedelta(days=(last.weekday() + 1) % 7)
        start, end = [datetime.combine(last_sunday(m), datetime.min.time(), timezone.utc)
                      + timedelta(hours=1) for m in (3, 10)]
        return (now + timedelta(hours=3 if start <= now < end else 2)).date().isoformat()


def _download_html(url, timeout):
    request = urllib.request.Request(url, headers={
        "User-Agent": "Mozilla/5.0 Loto649/selection-v4-target5",
        "Accept": "text/html", "Cache-Control": "no-cache"})
    for attempt in range(5):
        try:
            with urllib.request.urlopen(request, timeout=timeout, context=context_https()) as response:
                body = response.read(8_000_001)
                if len(body) > 8_000_000:
                    raise LotoDataExtractionError("Arhiva depaseste dimensiunea acceptata.")
                return body.decode(response.headers.get_content_charset() or "utf-8", errors="replace"), response.url
        except OSError as exc:
            if isinstance(getattr(exc, "reason", exc), ssl.SSLCertVerificationError):
                raise LotoDataExtractionError("Certificatul HTTPS nu poate fi validat nici cu certificatele CA incluse.") from exc
            if isinstance(exc, urllib.error.HTTPError) and exc.code not in (429, 500, 502, 503, 504):
                raise LotoDataExtractionError(f"Sursa a raspuns cu HTTP {exc.code}: {url}") from exc
            if attempt == 4:
                raise LotoDataExtractionError(f"Sursa indisponibila: {url}: {exc}") from exc
            time.sleep(min(2 ** attempt, 8))


LATEST_RESULTS_URL = "https://www.loto49.ro/extragere-loto.php"
_MONTHS_RO = "ianuarie februarie martie aprilie mai iunie iulie august septembrie octombrie noiembrie decembrie".split()


def extract_latest_results649(html, source_url, today=None):
    actual = urlparse(source_url)
    if (actual.scheme, actual.netloc, actual.path) != ("https", "www.loto49.ro", "/extragere-loto.php"):
        return []
    today = today or bucharest_today()
    clean = re.sub(r"<!--[\s\S]*?-->", "", html)
    clean = re.sub(r"<(script|style)\b[^>]*>[\s\S]*?</\1\s*>", "", clean, flags=re.I)
    headings = list(re.finditer(r"<h([1-6])\b[^>]*>([\s\S]*?)</h\1\s*>", clean, re.I))
    results = []
    for index, heading in enumerate(headings):
        text = "".join(c for c in unicodedata.normalize("NFD", _decode_cell(heading[2])) if not unicodedata.combining(c)).lower()
        if not re.match(r"rezultate\s+(?:tragerea\s+)?loto\s+6\s*/\s*49\s*[-\u2013\u2014]", text):
            continue
        match = re.search(r"\b(\d{1,2})\s+([a-z]+)\s+(\d{4})\b", text)
        if not match or match[2] not in _MONTHS_RO:
            continue
        day = _normalize_date(f"{match[3]}-{_MONTHS_RO.index(match[2]) + 1}-{match[1]}")
        if not day or day > today:
            continue
        body = _decode_cell(clean[heading.end():headings[index + 1].start() if index + 1 < len(headings) else None])
        balls = re.match(r"^(\d{1,2}(?:\s*,\s*\d{1,2}){5})(?!\d|\s*,\s*\d)(?:\s|$)", body)
        if balls:
            nums = sorted(int(n.strip()) for n in balls[1].split(","))
            if valid_draw(nums):
                results.append({"date": day, "numbers": nums})
    return normalize_draws(results)


def merge_latest_results649(archived, latest):
    merged = list(archived)
    for draw in latest:
        same_day = [row for row in merged if row["date"] == draw["date"]]
        if any(row["numbers"] == draw["numbers"] for row in same_day):
            continue
        if same_day:
            raise LotoDataExtractionError(f"Rezultatele 6/49 sunt in conflict pentru {draw['date']}.")
        merged.append(draw)
    return normalize_draws(merged)


def download_all_loto_data(config):
    rows = []
    print("Descarc istoricul complet din cele sapte arhive...")
    for index, url in enumerate(config.archive_urls, 1):
        if index > 1:
            time.sleep(config.sleep_between_requests)
        text, final_url = _download_html(archive_request_url(url, time.time_ns()), config.request_timeout)
        parsed = extract_draws_from_html(text, final_url)
        if not parsed:
            raise LotoDataExtractionError(f"Nu s-au extras date din {url}.")
        print(f"[{index}/{len(config.archive_urls)}] {len(parsed)} extrageri")
        rows.extend(parsed)
    draws = normalize_draws(rows)
    if len(draws) < 30:
        raise LotoDataExtractionError("Istoric insuficient pentru generare.")
    try:
        text, final_url = _download_html(LATEST_RESULTS_URL + "?_history_refresh=" + str(time.time_ns()), min(config.request_timeout, 12))
        latest = extract_latest_results649(text, final_url)
    except LotoDataExtractionError as exc:
        print("ATENTIE: rezultatele recente nu au putut fi verificate:", exc)
    else:
        if latest:
            draws = merge_latest_results649(draws, latest)
        else:
            print("ATENTIE: pagina recenta nu contine rezultate datate valide.")
    print("Ultima extragere inclusa:", draws[-1]["date"], draws[-1]["numbers"])
    return draws


def random649(seed):
    """Mulberry32: operatiile pe 32 biti reproduc Math.imul / >>> din JS."""
    state = seed & MASK
    def random():
        nonlocal state
        state = (state + 0x6D2B79F5) & MASK
        value = ((state ^ (state >> 15)) * (state | 1)) & MASK
        value ^= (value + (((value ^ (value >> 7)) * (value | 61)) & MASK)) & MASK
        return ((value ^ (value >> 14)) & MASK) / 4294967296
    return random


def hash_text(text):
    value = 2166136261
    for character in text:
        value = ((value ^ ord(character)) * 16777619) & MASK
    return value


def history_hash(draws):
    text = ";".join(f"{d['date']}:{','.join(map(str, d['numbers']))}" for d in draws)
    return hash_text(text)


def accumulator(draws=()):
    state = {"total": 0, "frequency": [0] * 50, "pairs": [0] * 2500,
             "lastSeen": [-1] * 50}
    for draw in draws:
        append(state, draw)
    return state


def append(state, draw):
    for n in draw["numbers"]:
        state["frequency"][n] += 1
        state["lastSeen"][n] = state["total"]
    for a, b in itertools.combinations(sorted(draw["numbers"]), 2):
        state["pairs"][a * 50 + b] += 1
    state["total"] += 1


def js_sum(values):
    # Python 3.12 compenseaza sum(float); JS reduce aduna secvential.
    total = 0
    for value in values:
        total += value
    return total


def mean(values):
    return js_sum(values) / max(1, len(values))


def accepted_improvement(values):
    average = mean(values)
    variance = js_sum((value - average) ** 2 for value in values) / max(1, len(values) - 1)
    standard_error = math.sqrt(variance / max(1, len(values)))
    return average, len(values) >= 60 and average > max(1e-9, 3 * standard_error)


def day_groups(draws, start=0):
    cursor = start
    while cursor < len(draws):
        end = cursor + 1
        while end < len(draws) and draws[end]["date"] == draws[cursor]["date"]:
            end += 1
        yield cursor, end
        cursor = end


def calibrate649(draws):
    result = {"frequencyInfluence": 0, "pairInfluence": 0, "delayInfluence": 0,
              "filter": False, "validationDraws": 0, "validationFrom": None,
              "validationTo": None, "criterion": "Brier, avantaj > 3 erori standard"}
    if len(draws) < 260:
        return result
    start = max(200, len(draws) - 200)
    while start > 0 and draws[start - 1]["date"] == draws[start]["date"]:
        start -= 1
    state = accumulator(draws[:start])
    lambdas = [0.25, 0.5]
    frequencies, pairs = [[], []], [[], []]
    for cursor, end in day_groups(draws, start):
        for target in draws[cursor:end]:
            winning = set(target["numbers"])
            for index, influence in enumerate(lambdas):
                freq_delta = pair_delta = 0.0
                for n in UNIVERSE:
                    posterior = (state["frequency"][n] + PRIOR_DRAWS * P_NUMBER) / (state["total"] + PRIOR_DRAWS)
                    probability = (1 - influence) * P_NUMBER + influence * posterior
                    y = int(n in winning)
                    freq_delta += (P_NUMBER - y) ** 2 - (probability - y) ** 2
                frequencies[index].append(freq_delta)
                for a, b in itertools.combinations(UNIVERSE, 2):
                    posterior = (state["pairs"][a * 50 + b] + PRIOR_DRAWS * P_PAIR) / (state["total"] + PRIOR_DRAWS)
                    probability = (1 - influence) * P_PAIR + influence * posterior
                    y = int(a in winning and b in winning)
                    pair_delta += (P_PAIR - y) ** 2 - (probability - y) ** 2
                pairs[index].append(pair_delta)
        for draw in draws[cursor:end]:
            append(state, draw)
    def choose(samples):
        candidates = []
        for influence, values in zip(lambdas, samples):
            average, accepted = accepted_improvement(values)
            if accepted:
                candidates.append((average, influence))
        return max(candidates, key=lambda item: item[0])[1] if candidates else 0
    result.update(frequencyInfluence=choose(frequencies), pairInfluence=choose(pairs),
                  validationDraws=len(draws) - start, validationFrom=draws[start]["date"],
                  validationTo=draws[-1]["date"])
    return result


def draw_profile(numbers):
    odd = sum(n % 2 for n in numbers)
    low = sum(n <= 24 for n in numbers)
    return {"sum": sum(numbers), "max": max(numbers), "odd": odd, "even": 6 - odd,
            "shape": "low-heavy" if low >= 4 else "high-heavy" if low <= 2 else "balanced"}


def sum_bucket(total):
    return "<120" if total < 120 else "120-149" if total < 150 else "150-179" if total < 180 else ">=180"


def max_zone(maximum):
    return "<=39" if maximum <= 39 else "40-44" if maximum <= 44 else "45-49"


def mode(values):
    counts = Counter(values)
    value, count = min(counts.items(), key=lambda item: (-item[1], str(item[0])))
    return value, count / len(values)


def model_from_state(state, config):
    scores = [0.0] * 50
    for n in UNIVERSE:
        posterior = (state["frequency"][n] + PRIOR_DRAWS * P_NUMBER) / (state["total"] + PRIOR_DRAWS)
        scores[n] = (1 - config["frequencyInfluence"]) * P_NUMBER + config["frequencyInfluence"] * posterior
    if config["delayInfluence"]:
        delays = [0] + [state["total"] - state["lastSeen"][n] for n in UNIVERSE]
        for n in UNIVERSE:
            scores[n] = ((1 - config["delayInfluence"]) * scores[n]
                         + config["delayInfluence"] * 6 * delays[n] / sum(delays))
    return {**state, "scores": scores, "config": config}


def analyse649(draws, fixed_config=None):
    if not draws:
        raise LotoDataExtractionError("Istoricul 6/49 este gol.")
    for draw in draws:
        _assert_draw649(draw)
    config = fixed_config if fixed_config is not None else calibrate649(draws)
    model = model_from_state(accumulator(draws), config)
    ranked = sorted(UNIVERSE, key=lambda n: (-model["frequency"][n], n))
    model["top_numbers"] = [{"n": n, "score": model["scores"][n], "freq": model["frequency"][n],
                             "delay": model["total"] - 1 - model["lastSeen"][n]} for n in ranked[:12]]
    model["top_pairs"] = sorted(
        [{"a": a, "b": b, "count": model["pairs"][a * 50 + b], "expected": model["total"] * P_PAIR,
          "regularised_ratio": (model["pairs"][a * 50 + b] + PRIOR_DRAWS * P_PAIR) / ((model["total"] + PRIOR_DRAWS) * P_PAIR)}
         for a, b in itertools.combinations(UNIVERSE, 2)],
        key=lambda pair: (-pair["count"], pair["a"], pair["b"]))[:8]
    profiles = [draw_profile(d["numbers"]) for d in draws]
    target = {}
    for name, values in (
        ("sum", [sum_bucket(p["sum"]) for p in profiles]),
        ("max", [max_zone(p["max"]) for p in profiles]),
        ("shape", [p["shape"] for p in profiles]),
        ("ip", [f"{p['odd']}/{p['even']}" for p in profiles]),
    ):
        target[name], target[name + "_p"] = mode(values)
    model.update(target_profile=target, historySeed=history_hash(draws),
                 cycle_date=max(draw["date"] for draw in draws))
    return model


def sample(numbers, count, scores, random):
    available, chosen = list(numbers), []
    while len(chosen) < count:
        threshold = random() * js_sum(scores[n] for n in available)
        index = len(available) - 1
        for i, n in enumerate(available):
            threshold -= scores[n]
            if threshold < 0:
                index = i
                break
        chosen.append(available.pop(index))
    return sorted(chosen)


def common(a, b):
    return len(set(a).intersection(b))


def valid_profile(ticket):
    return (97.5 <= sum(ticket) <= 202.5 and 2 <= sum(n % 2 for n in ticket) <= 4
            and 2 <= sum(n <= 24 for n in ticket) <= 4)


def pair_support(ticket, model):
    if not model["config"]["pairInfluence"]:
        return 0
    score = 0.0
    for a, b in itertools.combinations(ticket, 2):
        ratio = (model["pairs"][a * 50 + b] + PRIOR_DRAWS * P_PAIR) / ((model["total"] + PRIOR_DRAWS) * P_PAIR)
        score += max(-1, min(1, ratio - 1))
    return model["config"]["pairInfluence"] * score / 15


def check_options(n, seed, extra):
    if type(n) is not int or not 1 <= n <= 50:
        raise ValueError("Numarul de bilete trebuie sa fie intre 1 si 50.")
    if type(seed) is not int or not 0 <= seed <= MASK:
        raise ValueError("Seed-ul trebuie sa fie intre 0 si 4294967295.")
    if type(extra) is not int or not 0 <= extra <= 10:
        raise ValueError("Extinderea trebuie sa fie intre 0 si 10 numere suplimentare.")


def permutation649(numbers, random):
    shuffled = list(numbers)
    for i in range(len(shuffled) - 1, 0, -1):
        j = math.floor(random() * (i + 1))
        shuffled[i], shuffled[j] = shuffled[j], shuffled[i]
    return shuffled


def remaining_coverage649(shuffled, random):
    """48 linii afine ramase; oricare doua au cel mult un punct comun."""
    def cell(x, y):
        return shuffled[y * 6 + x if x < 6 else 42 + y if y < 6 else 48]
    lines = [[cell(x, y) for y in range(7)] for x in range(6)]
    for slope in range(1, 7):
        for intercept in range(7):
            lines.append([cell(x, (slope * x + intercept) % 7) for x in range(7)])
    result = []
    for line in permutation649(lines, random):
        omit = math.floor(random() * len(line))
        result.append(sorted(number for index, number in enumerate(line) if index != omit))
    return result


def _generate_pack649(model, n=6, seed=649, extra9=1, diagnostic=False):
    check_options(n, seed, extra9)
    cycle_date = model.get("cycle_date")
    if not _valid_day(cycle_date):
        raise ValueError("Generarea necesita data ultimei extrageri istorice valide.")
    cycle = f"{ENGINE_VERSION}|{cycle_date}|{seed}"
    random = random649(hash_text(f"{cycle}|base"))
    scores = model["scores"] if diagnostic else [1] * 50
    shuffled = None if diagnostic else permutation649(UNIVERSE, random)
    remaining = None if diagnostic else remaining_coverage649(shuffled, random)
    selected, union = [], set()
    for index in range(n):
        best, quality = None, -math.inf
        if not diagnostic:
            best = sorted(shuffled[index * 6:index * 6 + 6]) if index < 8 else remaining[index - 8]
        else:
            for _ in range(128):
                ticket = sample(UNIVERSE, 6, scores, random)
                if any(common(previous, ticket) > MAX_SHARED for previous in selected):
                    continue
                if model["config"]["filter"] and not valid_profile(ticket):
                    continue
                fresh = sum(number not in union for number in ticket)
                overlap = sum(common(previous, ticket) for previous in selected)
                candidate_quality = fresh * 10 - overlap + pair_support(ticket, model)
                if candidate_quality > quality:
                    best, quality = ticket, candidate_quality
                if fresh == 6 and not model["config"]["pairInfluence"]:
                    break
        if best is None:
            raise ValueError("Nu s-a gasit un pachet cu suprapunere de maximum 2. Foloseste alt seed sau mai putine bilete.")
        selected.append(best)
        union.update(best)
    tickets = []
    for nums in selected:
        profile = draw_profile(nums)
        tickets.append({"nums": nums, "sum": profile["sum"],
                        "ip": f"{profile['odd']}/{profile['even']}", "shape": profile["shape"]})
    extensions = []
    for index, ticket in enumerate(selected):
        extension_random = random649(hash_text(f"{cycle}|extra|{index}"))
        extensions.append(sorted(ticket + sample([number for number in UNIVERSE if number not in ticket],
                                                 extra9, scores, extension_random)))
    overlaps = [common(a, b) for a, b in itertools.combinations(selected, 2)]
    return {"tickets": tickets, "extensions": extensions,
            "generation": {"mode": "diagnostic" if diagnostic else GENERATION_MODE,
                           "cycle_date": cycle_date, "seed": seed,
                           "disjoint_prefix": 0 if diagnostic else min(n, 8)},
            "coverage": {"distinct_numbers": len(union), "unique_triples": n * 20,
                         "mean_overlap": mean(overlaps), "max_overlap": max(overlaps, default=0),
                         "max_allowed_overlap": MAX_SHARED}}


def generate649(model, n=6, seed=649, extra9=1):
    """Productie uniforma; calibrarea nu modifica numerele generate."""
    return _generate_pack649(model, n, seed, extra9)


def _valid_day(value):
    if not isinstance(value, str) or not re.fullmatch(r"\d{4}-\d{2}-\d{2}", value):
        return False
    try:
        return date.fromisoformat(value).isoformat() == value
    except ValueError:
        return False


def _valid_numbers649(numbers, minimum=6, maximum=None):
    maximum = minimum if maximum is None else maximum
    return (isinstance(numbers, (list, tuple)) and minimum <= len(numbers) <= maximum
            and all(type(number) is int and 1 <= number <= 49 for number in numbers)
            and len(set(numbers)) == len(numbers))


def _assert_draw649(draw):
    if (not isinstance(draw, dict) or not _valid_numbers649(draw.get("numbers"))
            or "joker" in draw):
        raise ValueError("Evaluarea necesita o extragere 6/49 valida, separata de Joker.")


def _chronological_draws649(draws):
    for draw in draws:
        _assert_draw649(draw)
        if not _valid_day(draw.get("date")):
            raise ValueError("Data extragerii 6/49 este invalida.")
    return sorted(draws, key=lambda draw: (draw["date"], ",".join(map(str, draw["numbers"]))))


def combinations649(n, k=6):
    if type(n) is not int or type(k) is not int or n < 0 or k < 0 or k > n:
        return 0
    return math.comb(n, k)


def _hit_metrics(hits, exact=None, paid=None):
    exact_hits = [hits.count(value) for value in range(7)] if exact is None else exact
    paid = len(hits) if paid is None else paid
    result = {"hits": hits, "best_hits": max((min(6, value) for value in hits), default=0),
              "total_hits": sum(count * hits for hits, count in enumerate(exact_hits)),
              "variants": paid, "paid_variants": paid, "exact_hits": exact_hits}
    result.update({f"variants_ge{hits}": sum(exact_hits[hits:]) for hits in (3, 4, 5, 6)})
    return result


def evaluate649(tickets, draw):
    _assert_draw649(draw)
    if not isinstance(tickets, (list, tuple)) or any(not _valid_numbers649(ticket) for ticket in tickets):
        raise ValueError("Fiecare varianta simpla trebuie sa aiba sase numere distincte intre 1 si 49.")
    return _hit_metrics([common(ticket, draw["numbers"]) for ticket in tickets])


def _combine_systems(systems):
    exact = [sum(system["exact_hits"][hits] for system in systems) for hits in range(7)]
    return {**_hit_metrics([hits for system in systems for hits in system["hits"]], exact,
                          sum(system["paid_variants"] for system in systems)),
            "systems": len(systems), "per_system": systems}


def evaluateSystem649(extensions, draw):
    _assert_draw649(draw)
    if (not isinstance(extensions, (list, tuple))
            or any(not _valid_numbers649(ticket, 6, 16) for ticket in extensions)):
        raise ValueError("Un sistem 6/49 trebuie sa contina intre 6 si 16 numere distincte.")
    systems = []
    for ticket in extensions:
        hits = common(ticket, draw["numbers"])
        exact = [combinations649(hits, value) * combinations649(len(ticket) - hits, 6 - value)
                 for value in range(7)]
        systems.append({**_hit_metrics([hits], exact, combinations649(len(ticket))),
                        "size": len(ticket), "matched_numbers": hits, "distinct_numbers": len(ticket)})
    return _combine_systems(systems)


def summary(rows, n, repetitions=1, include_positions=True):
    total_paid = sum(row["paid_variants"] for row in rows)
    result = {"draws": len(rows) / repetitions,
              "mean_hits": mean([row["total_hits"] / row["paid_variants"] if row["paid_variants"] else 0 for row in rows]),
              "mean_best": mean([row["best_hits"] for row in rows]),
              "exact_hits": [sum(row["exact_hits"][hits] for row in rows) / repetitions for hits in range(7)],
              "paid_variants": mean([row["paid_variants"] for row in rows]),
              "total_paid_variants": total_paid / repetitions,
              "mean_distinct": mean([row.get("distinct_numbers", 0) for row in rows]), "repetitions": repetitions}
    for hits in (3, 4, 5, 6):
        winners = sum(row[f"variants_ge{hits}"] for row in rows)
        result[f"draws_ge{hits}"] = sum(row["best_hits"] >= hits for row in rows) / repetitions
        result[f"variants_ge{hits}"] = winners / repetitions
        result[f"rate_ge{hits}"] = winners / total_paid if total_paid else 0
    if include_positions:
        def subset(row, start, end):
            metrics = (_combine_systems(row["per_system"][start:end]) if "per_system" in row
                       else _hit_metrics(row["hits"][start:end]))
            return {**metrics, "distinct_numbers": 0}
        result["positions"] = [{"position": index + 1,
                                **summary([subset(row, index, index + 1) for row in rows if len(row["hits"]) > index],
                                          1, repetitions, False)} for index in range(min(6, n))]
        result["group_3_5"] = summary([subset(row, 2, 5) for row in rows if len(row["hits"]) >= 5], 3, repetitions, False)
    return result


def benchmark(tests, n, seed, extra9=1, diversified=False):
    random, scores, rows, extended_rows = random649(seed ^ 0x35F876), [1] * 50, [], []
    extension_random = random649(seed ^ 0xA519E4)
    for repeat in range(20):
        for target in tests:
            if diversified:
                pack = generate649({"cycle_date": target["training_cutoff"]}, n,
                                   hash_text(f"{seed}|uniform-reference|{repeat}"), extra9)
                tickets, extensions = [ticket["nums"] for ticket in pack["tickets"]], pack["extensions"]
            else:
                tickets, seen = [], set()
                while len(tickets) < n:
                    ticket = sample(UNIVERSE, 6, scores, random)
                    key = tuple(ticket)
                    if key not in seen:
                        seen.add(key)
                        tickets.append(ticket)
                extensions = [ticket + sample([number for number in UNIVERSE if number not in ticket],
                                               extra9, scores, extension_random) for ticket in tickets]
            rows.append({**evaluate649(tickets, target),
                         "distinct_numbers": len(set(itertools.chain.from_iterable(tickets)))})
            if extra9:
                extended_rows.append({**evaluateSystem649(extensions, target),
                                      "distinct_numbers": len(set(itertools.chain.from_iterable(extensions)))})
    return {"simple": summary(rows, n, 20), "extended": summary(extended_rows, n, 20)}


def backtest649(draws, n=6, seed=649, window=500, diagnostics=False, extra9=1):
    draws = _chronological_draws649(draws)
    check_options(n, seed, extra9)
    if type(window) is not int or not 1 <= window <= 500:
        raise ValueError("Fereastra de backtest trebuie sa fie intre 1 si 500.")
    start = max(260, len(draws) - window)
    if start >= len(draws):
        raise ValueError("Sunt necesare cel putin 261 de extrageri pentru validare si test.")
    while start > 0 and draws[start - 1]["date"] == draws[start]["date"]:
        start -= 1
    calibration = calibrate649(draws[:start])
    state = accumulator(draws[:start])
    rows, extended_rows, diagnostic_rows = [], [], {"frequency": [], "delay": [], "filter": []}
    for cursor, end in day_groups(draws, start):
        model = {**model_from_state(state, calibration), "cycle_date": draws[cursor - 1]["date"]}
        generated = generate649(model, n, seed, extra9)
        variants = {}
        if diagnostics:
            for name, change in (("frequency", {"frequencyInfluence": 0.5}),
                                 ("delay", {"delayInfluence": 0.3}), ("filter", {"filter": True})):
                variant = {**model_from_state(state, {**calibration, **change}), "cycle_date": model["cycle_date"]}
                variants[name] = _generate_pack649(variant, n, seed, 0, diagnostic=True)
        for target in draws[cursor:end]:
            rows.append({"date": target["date"], "numbers": target["numbers"], "training_cutoff": model["cycle_date"],
                         **evaluate649([t["nums"] for t in generated["tickets"]], target),
                         "distinct_numbers": generated["coverage"]["distinct_numbers"]})
            if extra9:
                extended_rows.append({"date": target["date"], **evaluateSystem649(generated["extensions"], target),
                                      "distinct_numbers": len(set(itertools.chain.from_iterable(generated["extensions"])))})
            for name, pack in variants.items():
                diagnostic_rows[name].append({**evaluate649([t["nums"] for t in pack["tickets"]], target),
                                              "distinct_numbers": pack["coverage"]["distinct_numbers"]})
        for target in draws[cursor:end]:
            append(state, target)
    reference = benchmark(rows, n, seed, extra9)
    diversified = benchmark(rows, n, seed, extra9, diversified=True)
    return {"engine": ENGINE_VERSION, "generation_mode": GENERATION_MODE, "evaluation_version": EVALUATION_VERSION,
            "n": n, "extra9": extra9, "seed": seed,
            "first_test": rows[0]["date"], "last_test": rows[-1]["date"],
            "calibration": calibration, "calibration_cutoff": draws[start - 1]["date"],
            "result": summary(rows, n), "extended": summary(extended_rows, n),
            "baseline": reference["simple"], "baseline_extended": reference["extended"],
            "diversified_baseline": diversified["simple"], "diversified_baseline_extended": diversified["extended"],
            "diagnostics": {name: summary(r, n) for name, r in diagnostic_rows.items() if r},
            "rows": rows,
            "methodology": "Generare uniforma reproductibila prin seed si ultima zi istorica; primele 8 bilete au numere distincte intre ele; calibrarea influenteaza numai comparatiile diagnostice; date de antrenare numai din zile anterioare; referinte uniforme cu acelasi buget; sistemele extra sunt evaluate separat la costul C(k,6) variante simple fiecare."}



# Selectia v4-target5 foloseste acelasi calcul ca motorul JavaScript pregatit.
SELECTION_VERSION = "649-selection-v4-target5"
P = 6 / 49
TOTAL = math.comb(49, 6)
P_FIVE_SUBSET = 44 / TOTAL
WINDOWS = (50, 100, 250)
CALIBRATION_WEIGHTS = (0.05, 0.1)
simple_sum = js_sum
hash649 = hash_text
Random649 = random649
shuffle649 = permutation649
sample649 = sample


class FiveModel:
    def __init__(self, weights):
        self.weights = weights
        e, f, g, h = [[0.0] * size for size in (7, 6, 6, 6)]
        e[0] = f[0] = 1.0
        self.total = 0.0
        for w in weights[1:]:
            self.total += w
            for k in range(6, 0, -1):
                e[k] += w * e[k - 1]
            for k in range(5, 0, -1):
                h[k] += w * w * (h[k - 1] + 2 * w * g[k - 1] + w * w * f[k - 1])
                g[k] += w * w * (g[k - 1] + w * f[k - 1])
                f[k] += w * w * f[k - 1]
        self.normaliser = e[6]
        self.squared = (self.total * self.total * f[5] - 2 * self.total * g[5] + h[5]) / (e[6] * e[6])

    def inclusion(self, numbers):
        product, total = 1.0, 0.0
        for n in numbers:
            product *= self.weights[n]
            total += self.weights[n]
        return product * (self.total - total) / self.normaliser

    def numerator(self, numbers):
        product, total, reciprocal = 1.0, 0.0, 0.0
        for n in numbers:
            product *= self.weights[n]
            total += self.weights[n]
            reciprocal += 1 / self.weights[n]
        return product * (1 + (self.total - total) * reciprocal)

    def gain(self, numbers):
        observed = simple_sum(self.inclusion(numbers[:i] + numbers[i + 1:]) for i in range(6))
        return (2 * observed - self.squared - 6 * P_FIVE_SUBSET) / (6 * P_FIVE_SUBSET)

def calibrate_selection649(draws):
    empty = dict(applied="uniform", window=0, weight=0, validation_draws=0,
                 target_hits=5, reason="Istoric insuficient pentru calibrare.")
    if len(draws) < 350:
        return empty
    prefixes = [[0] * 50]
    for draw in draws:
        counts = prefixes[-1].copy()
        for n in draw["numbers"]:
            counts[n] += 1
        prefixes.append(counts)
    start = max(250, len(draws) - 400)
    while start < len(draws) and draws[start - 1]["date"] == draws[start]["date"]:
        start += 1
    if start >= len(draws):
        return empty
    candidates = [dict(window=w, weight=a, values=[]) for w in WINDOWS for a in CALIBRATION_WEIGHTS]
    cursor = start
    while cursor < len(draws):
        end = cursor + 1
        while end < len(draws) and draws[end]["date"] == draws[cursor]["date"]:
            end += 1
        for candidate in candidates:
            window, weight = candidate["window"], candidate["weight"]
            weights = [0] + [1 - weight + weight * (prefixes[cursor][n] - prefixes[cursor - window][n]) / (window * P) for n in range(1, 50)]
            model = FiveModel(weights)
            candidate["values"].append(simple_sum(model.gain(d["numbers"]) for d in draws[cursor:end]) / (end - cursor))
        cursor = end
    average = lambda values: simple_sum(values) / max(1, len(values))
    accepted = []
    for candidate in candidates:
        values = candidate["values"]
        gain, count = average(values), len(values)
        variance = simple_sum((v - gain) ** 2 for v in values) / max(1, count - 1)
        error, halfway = math.sqrt(variance / count), count // 2
        if count >= 100 and gain > 3 * error and gain > 0 and average(values[:halfway]) > 0 and average(values[halfway:]) > 0:
            accepted.append({**candidate, "gain": gain, "error": error})
    validation = dict(validation_draws=len(draws) - start, validation_from=draws[start]["date"],
                      validation_to=draws[-1]["date"], validation_days=len(candidates[0]["values"]))
    if not accepted:
        return {**empty, **validation, "reason": "Ponderile recente nu au un avantaj stabil in validarea cronologica."}
    best = max(accepted, key=lambda c: c["gain"])
    return dict(applied="recent", window=best["window"], weight=best["weight"], target_hits=5,
                brier_gain=best["gain"], standard_error=best["error"], **validation,
                reason="Pondere recenta acceptata in validarea cronologica.")

def focus_five(tickets, model):
    selected = [list(ticket) for ticket in tickets]
    for _ in range(6):
        owner = [-1] * 50
        for i, ticket in enumerate(selected):
            for n in ticket:
                owner[n] = i
        qualities = [model.numerator(ticket) for ticket in selected]
        best, gain = None, 1e-10
        for a in range(6):
            for position in range(6):
                previous = selected[a][position]
                for n in range(1, 50):
                    b = owner[n]
                    if b == a or (b >= 0 and b < a):
                        continue
                    left = selected[a].copy()
                    left[position] = n
                    right = [previous if v == n else v for v in selected[b]] if b >= 0 else None
                    delta = model.numerator(left) - qualities[a] + (model.numerator(right) - qualities[b] if right is not None else 0)
                    if delta > gain:
                        gain, best = delta, (a, b, left, right)
        if best is None:
            break
        a, b, left, right = best
        selected[a] = left
        if right is not None:
            selected[b] = right
    return [sorted(ticket) for ticket in selected]

def _predict_selection649(history, mode="auto", seed=649, window=100, weight=0.1, policy=None):
    if mode not in ("uniform", "auto", "recent") or window not in WINDOWS:
        raise ValueError("Mod sau fereastra invalida.")
    if type(seed) is not int or not 0 <= seed <= 0xffffffff or not math.isfinite(weight) or not 0 <= weight <= 0.25:
        raise ValueError("Seed: intreg 0..4294967295; pondere: 0..0.25.")
    if not history:
        raise ValueError("Istoricul este gol.")
    day = history[-1]["date"]
    if policy is None:
        policy = calibrate_selection649(history) if mode == "auto" else dict(applied=mode,
            window=window if mode == "recent" else 0, weight=weight if mode == "recent" else 0,
            reason="Ponderare recenta experimentala, aleasa explicit." if mode == "recent" else "Selectie uniforma.")
    window, weight = policy["window"], policy["weight"]
    if policy["applied"] != "recent" or not weight:
        random = Random649(hash649(f"{ENGINE_VERSION}|{day}|{seed}|base"))
        chosen = shuffle649(range(1, 50), random)
        tickets = [sorted(chosen[i * 6:i * 6 + 6]) for i in range(6)]
    else:
        if len(history) < window:
            raise ValueError("Istoricul este prea scurt pentru fereastra selectata.")
        counts = [0] * 50
        for draw in history[-window:]:
            for n in draw["numbers"]:
                counts[n] += 1
        scores = [0] + [(1 - weight) * P + weight * counts[n] / window for n in range(1, 50)]
        random = Random649(hash649(f"{SELECTION_VERSION}|{day}|{seed}|{window}|{weight:.15g}"))
        chosen = shuffle649(sample649(range(1, 50), 36, scores, random), random)
        model = FiveModel([0] + [s / P for s in scores[1:]])
        tickets = focus_five([chosen[i * 6:i * 6 + 6] for i in range(6)], model)
    if len(tickets) != 6 or len(set(n for t in tickets for n in t)) != 36:
        raise AssertionError("Pachetul trebuie sa contina 6 variante disjuncte de cate 6 numere.")
    return dict(engine=ENGINE_VERSION, selection_version=SELECTION_VERSION, seed=seed,
                history_last_date=day, history_draws=len(history), latest_draw=history[-1],
                target_hits=5, same_variant=True, tickets=tickets,
                selection={"requested": mode, **policy},
                uniform_probability_ge5=1554 / TOTAL)


def target_five649(tickets):
    outcomes, quintuples = set(), set()
    for ticket in tickets:
        outcomes.add(tuple(sorted(ticket)))
        for omitted in range(6):
            five = [n for i, n in enumerate(ticket) if i != omitted]
            quintuples.add(tuple(sorted(five)))
            for n in UNIVERSE:
                if n not in ticket:
                    outcomes.add(tuple(sorted(five + [n])))
    upper = min(TOTAL, len(tickets) * 259)
    return dict(hits=5, same_variant=True, unique_quintuples=len(quintuples),
                favourable_draws=len(outcomes), total_possible_draws=TOTAL,
                uniform_probability=len(outcomes) / TOTAL,
                uniform_upper_bound=upper / TOTAL, reaches_uniform_bound=len(outcomes) == upper,
                assumptions="Extragere uniforma si independenta; minimum 5 pe aceeasi varianta simpla.")


def select649(draws, n=6, seed=649, extra9=0, selection_mode="auto", history_window=100, frequency_weight=0.1, model=None):
    history = normalize_draws(draws)
    if selection_mode not in ("uniform", "auto", "recent"):
        raise ValueError("Modul de selectie nu este valid.")
    if history_window not in WINDOWS or not math.isfinite(frequency_weight) or not 0 <= frequency_weight <= 0.25:
        raise ValueError("Fereastra: 50/100/250; ponderea: 0..0.25.")
    if selection_mode != "uniform" and (n != 6 or extra9 != 0):
        raise ValueError("Selectia adaptiva foloseste exact 6 variante simple fara extra. Pentru alte dimensiuni foloseste --selection uniform.")
    pack = generate649(model or {"cycle_date": history[-1]["date"]}, n, seed, extra9)
    if selection_mode == "uniform":
        policy = dict(requested="uniform", applied="uniform", window=0, weight=0, reason="Selectie uniforma.")
    else:
        selected = _predict_selection649(history, selection_mode, seed, history_window, frequency_weight)
        policy = selected["selection"]
        if policy["applied"] == "recent" and policy["weight"]:
            tickets = []
            for nums in selected["tickets"]:
                profile = draw_profile(nums)
                tickets.append({"nums": nums, "sum": profile["sum"],
                                "ip": f"{profile['odd']}/{profile['even']}", "shape": profile["shape"]})
            pack["tickets"] = tickets
            pack["extensions"] = [ticket["nums"].copy() for ticket in tickets]
            pack["generation"].update(mode="recent_weighted_coverage", selection_version=SELECTION_VERSION,
                                      target_hits=5, objective="model_probability_ge5_same_variant")
    pack["selection"] = {"version": SELECTION_VERSION, "target_hits": 5, **policy}
    pack["target"] = target_five649([ticket["nums"] for ticket in pack["tickets"]])
    return pack


def backtest_selection649(draws, n=6, seed=649, window=400, diagnostics=False, extra9=0,
                          selection_mode="auto", history_window=100, frequency_weight=0.1):
    history = normalize_draws(draws)
    baseline = backtest649(history, n, seed, window, diagnostics, extra9)
    training = [draw for draw in history if draw["date"] < baseline["first_test"]]
    policy = calibrate_selection649(training) if selection_mode == "auto" else None
    mode = policy["applied"] if policy else selection_mode
    win = (policy["window"] or history_window) if policy else history_window
    weight = policy["weight"] if policy else frequency_weight
    rows, current_date, pack = [], None, None
    for row in baseline["rows"]:
        if row["date"] != current_date:
            current_date = row["date"]
            before = [draw for draw in history if draw["date"] < current_date]
            pack = select649(before, n, seed, extra9, mode, win, weight,
                             {"cycle_date": row["training_cutoff"]})
        rows.append({**row, **evaluate649([t["nums"] for t in pack["tickets"]], row),
                     "distinct_numbers": pack["coverage"]["distinct_numbers"]})
    return {**baseline, "rows": rows, "result": summary(rows, n), "target_hits": 5,
            "target": pack["target"], "generation_mode": pack["generation"]["mode"],
            "selection": {"requested": selection_mode, **(policy or pack["selection"])},
            "methodology": "Minimum 5 pe aceeasi varianta. Parametrii sunt fixati inaintea testului; antrenare numai pe zile anterioare; acelasi buget."}


class CombinedAnalyzer:
    """Interfata simpla pentru import; implementarea este motorul unic de pe site."""
    def __init__(self, draws):
        # Accepta si DataFrame-ul din vechiul script, fara dependenta obligatorie pandas.
        if hasattr(draws, "to_dict"):
            draws = [{"date": str(row["data"]), "numbers": [int(row[f"n{i}"]) for i in range(1, 7)]}
                     for row in draws.to_dict("records")]
        self.draws = normalize_draws(draws)
        self.model = None

    def fit(self):
        self.model = analyse649(self.draws)
        return self

    def generate_tickets(self, count=6, seed=649, extra=0, selection_mode="auto", history_window=100, frequency_weight=0.1):
        if self.model is None:
            raise RuntimeError("Apeleaza fit() inainte de generare.")
        return select649(self.draws, count, seed, extra, selection_mode, history_window, frequency_weight, self.model)

    def report(self):
        if self.model is None:
            raise RuntimeError("Apeleaza fit() inainte de raport.")
        config = self.model["config"]
        print(f"\nMotor: {ENGINE_VERSION}; istoric: {len(self.draws)} extrageri")
        print(f"Interval: {self.draws[0]['date']} - {self.draws[-1]['date']}")
        print(f"Ciclu={self.model['cycle_date']}; selectie={SELECTION_VERSION}; tinta=5 pe aceeasi varianta")
        print(f"Calibrare descriptiva: frecventa={config['frequencyInfluence']}, perechi={config['pairInfluence']}; nu modifica biletele")
        print(f"Validare: {config['validationDraws']} extrageri; {config['criterion']}")
        print("\n=== FRECVENTE ISTORICE (descriptive) ===")
        for item in self.model["top_numbers"]:
            print(f"{item['n']:2d} | scor={item['score']:.6f} | freq={item['freq']} | delay={item['delay']}")
        print("\n=== PERECHI ISTORICE (descriptive) ===")
        for item in self.model["top_pairs"]:
            print(f"{item['a']:2d}-{item['b']:2d} | aparitii={item['count']}")
        print("\nProfil istoric descriptiv:", self.model["target_profile"])


def main(argv=None):
    # La executarea unei celule, sys.argv apartine kernelului Jupyter.
    # %run si terminalul seteaza sys.argv[0] la script si isi pastreaza optiunile.
    # main([...]) permite parametri expliciti si in notebook.
    if argv is None:
        argv = [] if Path(sys.argv[0]).name == "ipykernel_launcher.py" else sys.argv[1:]
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--n", type=int, default=6, help="Numar bilete: 1..50 (implicit 6)")
    parser.add_argument("--seed", type=int, default=649, help="Seed: 0..4294967295")
    parser.add_argument("--extra", type=int, default=0, help="Numere suplimentare: 0..10 (implicit 0)")
    parser.add_argument("--selection", choices=("auto", "uniform", "recent"), default="auto")
    parser.add_argument("--history-window", type=int, choices=WINDOWS, default=100)
    parser.add_argument("--frequency-weight", type=float, default=0.1)
    parser.add_argument("--details", action="store_true", help="Afiseaza si statisticile istorice descriptive")
    parser.add_argument("--history-json", type=Path, help="Istoric local explicit, lista date/numbers; altfel descarca toate arhivele")
    parser.add_argument("--backtest", type=int, metavar="EXTRAGERI", help="Backtest cronologic: 1..500")
    parser.add_argument("--diagnostics", action="store_true", help="Comparatii diagnostice in backtest, fara a schimba motorul")
    parser.add_argument("--json", type=Path, help="Salveaza rezultatul si parametrii in JSON")
    args = parser.parse_args(argv)
    try:
        check_options(args.n, args.seed, args.extra)
        if args.backtest is not None and not 1 <= args.backtest <= 500:
            raise ValueError("Backtestul accepta 1..500 de extrageri.")
        config = LotoConfig(seed=args.seed, n_bilete=args.n, extra_9=args.extra)
        if args.history_json:
            raw = json.loads(args.history_json.read_text(encoding="utf-8-sig"))
            draws = normalize_draws(raw["draws"] if isinstance(raw, dict) else raw)
        else:
            draws = download_all_loto_data(config)
        analyzer = CombinedAnalyzer(draws).fit()
        pack = analyzer.generate_tickets(args.n, args.seed, args.extra, args.selection, args.history_window, args.frequency_weight)
        if args.details:
            analyzer.report()
        print(f"\nSelectie: {SELECTION_VERSION}; ceruta={args.selection}; aplicata={pack['selection']['applied']}")
        print(pack["selection"]["reason"])
        print("Ultima extragere folosita:", draws[-1]["date"], draws[-1]["numbers"])
        print(f"\n=== {math.ceil(args.n / 3)} BILETE / {args.n} VARIANTE SIMPLE (seed {args.seed}) ===")
        for index, ticket in enumerate(pack["tickets"], 1):
            print(f"Bilet {(index - 1) // 3 + 1}, varianta {'ABC'[(index - 1) % 3]}: {ticket['nums']}")
        print("Acoperire:", pack["coverage"])
        print("Tinta: minimum 5 potriviri pe cel putin una dintre variantele de cate 6 numere.")
        print(f"Probabilitate teoretica uniforma pentru acest pachet: {100 * pack['target']['uniform_probability']:.4f}%")
        if args.extra:
            print(f"\n=== EXTINDERI LA {6 + args.extra} NUMERE: {math.comb(6 + args.extra, 6)} variante simple / extindere ===")
            for index, extension in enumerate(pack["extensions"], 1):
                print(f"Extindere {index:2d}: {extension}")
        fingerprint = hashlib.sha256(json.dumps(draws, separators=(",", ":")).encode()).hexdigest()
        output = {"engine": ENGINE_VERSION, "generated_at": datetime.now(timezone.utc).isoformat(),
                  "parameters": {"n": args.n, "seed": args.seed, "extra9": args.extra, "selection_mode": args.selection, "history_window": pack["selection"]["window"], "frequency_weight": pack["selection"]["weight"], "target_hits": 5},
                  "history": {"total_draws": len(draws), "first_date": draws[0]["date"],
                              "last_date": draws[-1]["date"], "sha256": fingerprint},
                  "calibration": analyzer.model["config"], **pack}
        if args.backtest is not None:
            print("\nRulez backtestul cronologic si reperul aleatoriu (20 repetari)...")
            output["backtest"] = backtest_selection649(draws, args.n, args.seed, args.backtest, args.diagnostics, args.extra, args.selection, args.history_window, args.frequency_weight)
            for key in ("result", "baseline", "diagnostics"):
                print(f"{key}: {output['backtest'][key]}")
        if args.json:
            args.json.write_text(json.dumps(output, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            print(f"\nRezultat salvat: {args.json}")
        print("\nAcoperirea nu garanteaza un avantaj predictiv la extrageri independente.")
    except (ValueError, LotoDataExtractionError, OSError, KeyError, zlib.error) as exc:
        parser.exit(1, f"Eroare: {exc}\n")


if __name__ == "__main__":
    main()
