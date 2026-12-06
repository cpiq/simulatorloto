"""Generator Loto 6/49 pentru VS Code si Jupyter. Python 3.9+. 

Ruleaza fisierul pentru a genera 9 variante cu seed-ul 649. Data ultimei
extrageri se citeste de pe loto.ro si din arhiva curenta loto49.ro.
Pentru o rulare complet offline, indica data ultimei extrageri cunoscute.

    python3 predictie_loto649_uniform.py --data 2026-11-22

Pe Python 3.10+, truststore permite accesul la arhiva folosind certificatele
de incredere ale sistemului (Keychain pe macOS). In Jupyter se ruleaza astfel.

    %pip install truststore
    %run predictie_loto649_uniform.py

Dintr-un notebook poti citi toate perioadele publicate pe loto49.ro:

    from predictie_loto649_uniform import read_archive_draws
    istoric = read_archive_draws()
"""

import argparse
import re
import ssl
import sys
from collections.abc import Sequence
from datetime import date, datetime
from html.parser import HTMLParser
from http.client import HTTPException
from pathlib import Path
from typing import TypeVar
from urllib.error import URLError
from urllib.request import Request, urlopen

try:
    import truststore
except ImportError:
    truststore = None


DEFAULT_SEED = 649
DEFAULT_VARIANTS = 9
ENGINE_VERSION = "649-coverage-v2"
ARCHIVE_URLS = (
    "https://www.loto49.ro/arhiva-loto49-1993-2000.php",
    "https://www.loto49.ro/arhiva-loto49-2001-2005.php",
    "https://www.loto49.ro/arhiva-loto49-2006-2010.php",
    "https://www.loto49.ro/arhiva-loto49-2011-2015.php",
    "https://www.loto49.ro/arhiva-loto-6-49-din-perioada-2016-2019.php",
    "https://www.loto49.ro/arhiva-loto-6-49-din-perioada-2020-2023.php",
    "https://www.loto49.ro/arhiva-loto49.php",  # Arhiva curenta
)
OFFICIAL_RESULTS_URL = (
    "https://www.loto.ro/loto-new/newLotoSiteNexioFinalVersion/web/"
    "app2.php/jocuri/649_si_noroc/rezultate_extragere.html"
)
UINT32_MASK = (1 << 32) - 1
T = TypeVar("T")


class Random649:
    """Acelasi hash FNV-1a si acelasi generator pe 32 de biti ca in simulator."""

    def __init__(self, cycle_key: str):
        state = 2166136261
        for byte in cycle_key.encode("ascii"):
            state = ((state ^ byte) * 16777619) & UINT32_MASK
        self.state = state

    def index(self, size: int) -> int:
        """Indice in [0, size), echivalent cu Math.floor(random() * size)."""
        self.state = (self.state + 0x6D2B79F5) & UINT32_MASK
        value = self.state
        value = ((value ^ (value >> 15)) * (value | 1)) & UINT32_MASK
        mixed = (value ^ (value >> 7)) * (value | 61)
        value ^= (value + mixed) & UINT32_MASK
        unsigned = value ^ (value >> 14)
        return (unsigned * size) >> 32

    def shuffle(self, items: list[T]) -> None:
        for i in range(len(items) - 1, 0, -1):
            j = self.index(i + 1)
            items[i], items[j] = items[j], items[i]


def generate_variants(last_draw: date, seed: int, count: int) -> list[list[int]]:
    """Genereaza variantele simple in ordinea afisata de motorul 6/49."""
    if not 1 <= count <= 50:
        raise ValueError("Numarul de variante trebuie sa fie intre 1 si 50.")
    if not 0 <= seed <= UINT32_MASK:
        raise ValueError(f"Seed-ul trebuie sa fie intre 0 si {UINT32_MASK}.")

    rng = Random649(f"{ENGINE_VERSION}|{last_draw.isoformat()}|{seed}|base")
    numbers = list(range(1, 50))
    rng.shuffle(numbers)

    # Primele opt variante folosesc 48 de numere distincte.
    variants = [
        sorted(numbers[start:start + 6])
        for start in range(0, min(count, 8) * 6, 6)
    ]
    if count <= 8:
        return variants

    # De la varianta 9, motorul foloseste linii dintr-o grila 7 x 7.
    # Cele sapte randuri contin primele 42 de pozitii, completate cu
    # ultimele sapte pozitii pe coloana din dreapta.
    grid = [
        numbers[6 * row:6 * row + 6] + [numbers[42 + row]]
        for row in range(7)
    ]
    lines = [[row[col] for row in grid] for col in range(6)]
    for slope in range(1, 7):
        for intercept in range(7):
            lines.append([grid[(slope * col + intercept) % 7][col] for col in range(7)])
    rng.shuffle(lines)

    for line in lines[:count - 8]:
        omitted = rng.index(7)
        variants.append(sorted(line[:omitted] + line[omitted + 1:]))
    return variants


def iso_date(text: str) -> date:
    """Accepta exact formatul AAAA-LL-ZZ, inclusiv in versiunile noi de Python."""
    message = "Data trebuie sa fie o data calendaristica valida in format AAAA-LL-ZZ."
    try:
        value = date.fromisoformat(text)
    except ValueError as exc:
        raise ValueError(message) from exc
    if text != value.isoformat():
        raise ValueError(message)
    return value


class _ElementText(HTMLParser):
    """Extrage textul fiecarui rand de tabel sau paragraf, inclusiv din tagurile interne."""

    def __init__(self, element: str):
        super().__init__()
        self.element = element
        self.blocks: list[str] = []
        self.parts: list[str] | None = None

    def handle_starttag(self, tag, attrs):
        if tag == self.element:
            self.parts = []
        elif self.parts is not None and tag in ("td", "th", "br"):
            self.parts.append(" ")

    def handle_data(self, data):
        if self.parts is not None:
            self.parts.append(data)

    def handle_endtag(self, tag):
        if tag == self.element and self.parts is not None:
            self.blocks.append("".join(self.parts).strip())
            self.parts = None


def _read_blocks(url: str, element: str) -> list[str]:
    request = Request(
        url, headers={"Accept": "text/html", "User-Agent": "Loto649-Python/1.0"},
    )
    if truststore is None:
        context = ssl.create_default_context()
    else:
        context = truststore.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
    with urlopen(request, timeout=20, context=context) as response:
        document = response.read().decode(response.headers.get_content_charset() or "utf-8", errors="replace")
    parser = _ElementText(element)
    parser.feed(document)
    parser.close()
    return parser.blocks


def read_archive_draws(urls: Sequence[str] = ARCHIVE_URLS) -> list[tuple[date, tuple[int, ...]]]:
    """Citeste perechile (data, sase numere) si pastreaza extragerile speciale din aceeasi zi."""
    draws = []
    for url in urls:
        previous_count = len(draws)
        for row in _read_blocks(url, "tr"):
            fields = row.split()
            if len(fields) != 7:
                continue
            try:
                draw_date = iso_date(fields[0])
                numbers = tuple(int(field) for field in fields[1:])
            except ValueError:
                continue
            if len(set(numbers)) == 6 and all(1 <= number <= 49 for number in numbers):
                draws.append((draw_date, numbers))
        if len(draws) == previous_count:
            raise ValueError(f"Pagina {url} nu contine extrageri 6/49 valide.")
    return draws


def _official_draw_date() -> date:
    # Pe loto.ro, data rezultatului apare in paragraful de detalii al jocului.
    heading = re.compile(
        r"Detalii\s+c[aâ][sșş]tiguri\s+la\s+6\s*/\s*49\s+din\s*(\d{1,2}\.\d{1,2}\.\d{4})",
        re.IGNORECASE,
    )
    dates = []
    for paragraph in _read_blocks(OFFICIAL_RESULTS_URL, "p"):
        match = heading.fullmatch(paragraph)
        if match:
            dates.append(datetime.strptime(match.group(1), "%d.%m.%Y").date())
    if not dates:
        raise ValueError("Pagina Loteriei Romane nu contine data unui rezultat Loto 6/49.")
    return max(dates)


def latest_draw_date() -> date:
    current_archive = ARCHIVE_URLS[-1]
    results = []
    errors = []
    for url in (OFFICIAL_RESULTS_URL, current_archive):
        try:
            if url == OFFICIAL_RESULTS_URL:
                latest = _official_draw_date()
            else:
                latest = max(day for day, _ in read_archive_draws((url,)))
            results.append((latest, url))
        except (OSError, ValueError, HTTPException) as exc:
            print(f"Nu am putut citi {url} ({exc}).", file=sys.stderr)
            errors.append(exc)
    if not results:
        raise errors[0]
    latest, source = max(results, key=lambda result: result[0])
    print(f"Sursa datei folosite: {source}", file=sys.stderr)
    return latest


def resolve_date(manual_date: str | None) -> date:
    if manual_date is not None:
        return iso_date(manual_date)
    print("Citesc data ultimei extrageri de pe loto.ro si loto49.ro...", file=sys.stderr, flush=True)
    try:
        return latest_draw_date()
    except (OSError, ValueError, HTTPException) as exc:
        message = f"Arhiva indisponibila ({exc})."
        reason = exc.reason if isinstance(exc, URLError) else exc
        if isinstance(reason, ssl.SSLCertVerificationError):
            if truststore is None and sys.version_info >= (3, 10):
                message += (
                    " Pentru a folosi certificatele sistemului, instaleaza truststore"
                    " (%pip install truststore in Jupyter)."
                )
            else:
                message += (
                    " Verifica lantul de certificate al serverului si daca emitentul"
                    " este de incredere pe acest calculator."
                )
        if not sys.stdin.isatty():
            raise ValueError(f"{message} Pentru rulare offline, foloseste --data AAAA-LL-ZZ.") from exc
        print(message, file=sys.stderr)
        entered = input("Introdu data ultimei extrageri cunoscute (AAAA-LL-ZZ): ").strip()
        return iso_date(entered)


def main(argv: Sequence[str] = ()) -> int:
    parser = argparse.ArgumentParser(description="Loto 6/49 cu selectie uniforma, ca in simulator.")
    parser.add_argument("--data", metavar="AAAA-LL-ZZ", help="Data ultimei extrageri. Activeaza rularea offline.")
    parser.add_argument("--seed", type=int, default=DEFAULT_SEED, help="Seed reproductibil (implicit 649).")
    parser.add_argument("--variante", type=int, default=DEFAULT_VARIANTS, help="Numar de variante simple, 1-50 (implicit 9).")
    args = parser.parse_args(argv)
    try:
        last_draw = resolve_date(args.data)
        variants = generate_variants(last_draw, args.seed, args.variante)
    except ValueError as exc:
        parser.exit(2, f"Eroare: {exc}\n")
    except (KeyboardInterrupt, EOFError):
        parser.exit(1, "\nGenerare oprita.\n")

    print(f"Loto 6/49 | Selectie uniforma | Seed {args.seed}")
    print(f"Ultima extragere folosita: {last_draw.isoformat()}")
    print(f"Variante simple: {len(variants)} | Bilete: {(len(variants) + 2) // 3}")
    for index, variant in enumerate(variants):
        ticket, position = divmod(index, 3)
        if position == 0:
            print(f"\nBiletul {ticket + 1}")
        formatted = "  ".join(f"{number:02d}" for number in variant)
        print(f"  {'ABC'[position]}   {formatted}")
    return 0


if __name__ == "__main__":
    # In terminal si cu %run, sys.argv[0] indica fisierul executat.
    # Intr-o celula, argumentele procesului apartin kernelului Jupyter.
    script_file = globals().get("__file__")
    if script_file and Path(script_file).resolve() == Path(sys.argv[0]).resolve():
        main(sys.argv[1:])
    else:
        main()
