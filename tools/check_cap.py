"""Test the Python calculator without Node.js. Optional --compare-node checks both."""
import argparse
import csv
from itertools import combinations
from math import gcd, lcm, prod
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import cap


def require(condition, detail):
    if not condition:
        raise SystemExit(f"Check failed for {detail}")


def small_max(m, n):
    """Enumerate translates of cyclic subgroups, then search point subsets."""
    size = m * n
    lines = set()
    for dx in range(m):
        for dy in range(n):
            steps = lcm(m // gcd(m, dx), n // gcd(n, dy))
            if steps < 3:
                continue
            for x in range(m):
                for y in range(n):
                    lines.add(frozenset(
                        (x + t * dx) % m * n + (y + t * dy) % n
                        for t in range(steps)
                    ))
    forbidden = [[0] * size for _ in range(size)]
    for line in lines:
        mask = sum(1 << v for v in line)
        for u, v in combinations(line, 2):
            forbidden[u][v] |= mask
            forbidden[v][u] |= mask

    best = 1

    def extend(chosen, remaining):
        nonlocal best
        best = max(best, len(chosen))
        while len(chosen) + remaining.bit_count() > best:
            bit = remaining & -remaining
            remaining ^= bit
            u = bit.bit_length() - 1
            rest = remaining
            for v in chosen:
                rest &= ~forbidden[u][v]
            extend(chosen + [u], rest)

    # Translation takes a nonempty optimum to one containing the origin.
    extend([0], (1 << size) - 2)
    return best


def check_small(m, period):
    # The proved reduction to gcd(n, P) extends this finite table to every height.
    maxima = {d: small_max(m, d) for d in range(1, period+1) if period % d == 0}
    row = [maxima[gcd(n, period)] for n in range(1, period+1)]
    least = next(k for k in range(1, period+1) if row[k:] + row[:k] == row)
    require(least == period, (m, maxima, least))
    require(cap.bounds(m, cap.split(m)) == (least, least), m)
    print(f"Width {m}, maxima at divisors {maxima}, least shift {least}")


def cli(program, width, *flags):
    command = [sys.executable, str(ROOT / "cap.py")] if program == "python" else ["node", str(ROOT / "cap.mjs")]
    return subprocess.check_output(command + [str(width), *flags], text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-node", action="store_true")
    args = parser.parse_args()
    with (ROOT / "checks/period-cases.csv").open(newline="", encoding="utf8") as f:
        rows = [tuple(map(int, row)) for row in list(csv.reader(f))[1:]]
    require(len(rows) == len(set(m for m, _, _ in rows)) == 68, "case inventory")
    for m, low, high in rows:
        parts = cap.split(m)
        period = prod(v.height for v in parts)
        require(period % high == high % low == 0, m)
        require(cap.bounds(m, parts) == (low, high), m)
        output = "\n".join(cap.report(m)) + "\n"
        expected = f"Least period = {low}." if low == high else f"Proved divisibilities: {low} | least period | {high}"
        require(expected in output.splitlines(), (m, output))
    require([m for m, d, h in rows if d != h] == [625, 729, 2874, 2994], "unresolved intervals")
    print("64 exact values and four intervals matched the saved cases.")
    for m, period in ((2, 2), (3, 9), (4, 8)):
        check_small(m, period)

    saved = (ROOT / "output/width58.csv").read_text("ascii")
    require(cli("python", 58, "--csv") == saved, "width-58 CSV")
    for m in (2, 3, 4, 6, 12, 27, 30, 48, 58, 81, 125, 243, 343, 438, 496, 729):
        pts = list(cap.points(m))
        period = prod(v.height for v in cap.split(m))
        require(len(set(pts)) == len(pts) == 2*m, m)
        require(all(0 <= x < m and 0 <= y < period for x, y in pts), m)
        if args.compare_node:
            require(cli("python", m, "--csv") == cli("node", m, "--csv"), (m, "CSV"))
    for m in (243, 729):
        require(cli("python", m).splitlines() == list(cap.report(m)), m)
    print("The sample CSV at 58 matched. Sixteen constructions have the expected sizes and coordinate ranges.")
    if args.compare_node:
        widths = sorted(set(range(2, 121)) | {m for m, d, h in rows}
                        | {159, 241, 3858, 12786, 30125, 7**3 * 11**3, 29*127, 43*47, 43*89, 11**4})
        for m in widths:
            require(cli("node", m).splitlines() == list(cap.report(m)), m)
        print(f"Python and Node.js agreed on {len(widths)} reports and 16 complete CSV outputs.")


if __name__ == "__main__":
    main()
