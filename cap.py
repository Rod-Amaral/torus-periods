"""Compute proved period bounds or stream the construction at height P(m).

Python 3.11+ with only the standard library. See docs/results.md for theorem
ranges. Like cap.mjs, this covers selected formulas and omits the exponential
test for general widths.
"""
from dataclasses import dataclass
from math import prod
import re
import sys


@dataclass(frozen=True)
class Part:
    prime: int
    exponent: int
    width: int
    height_exponent: int

    @property
    def height(self):
        return self.prime ** self.height_exponent


def ceil_log(base, n):
    exponent, power = 0, 1
    while power < n:
        exponent += 1
        power *= base
    return exponent


def factors(n):
    p = 2
    while p * p <= n:
        a = 0
        while n % p == 0:
            a += 1
            n //= p
        if a:
            yield p, a
        p = 3 if p == 2 else p + 2
    if n > 1:
        yield n, 1


def split(m):
    if m < 2:
        raise ValueError("width must be at least 2")
    result = []
    for p, a in factors(m):
        w = p ** a
        stride = 2 if p == 2 else 3
        b = ceil_log(p, 2 * (m // w)) + stride * a - 2
        result.append(Part(p, a, w, b))
    return result


def primary(p, a):
    """Lower and upper exponents for the least period of a prime power."""
    if p == 2:
        return 2 * a - 1, 2 * a - 1
    if p == 3 and a >= 4:
        return 2 * a + 2, 5 * a // 2
    if p == 5 and a == 3:
        return 8, 8
    return (2 if a == 1 else 2 * a + 1), (3 * a - 1 if p == 5 else 5 * a // 2)


def bounds(m, parts):
    """Return d, D such that d divides L(m) and L(m) divides D."""
    # Individual Lean theorems in tools/examples.lean, listed in docs/examples.md.
    cases = {
        2_874: (1_541_491_098_624, 3_082_982_197_248),
        2_994: (1_672_904_254_464, 3_345_808_508_928),
        3_786: (5_350_060_689_408, 5_350_060_689_408),
        4_098: (6_268_179_105_792, 6_268_179_105_792),
        31_818: (27_206_692_038_918_144, 27_206_692_038_918_144),
        31_854: (27_268_292_076_650_496, 27_268_292_076_650_496),
        31_938: (27_412_296_386_494_464, 27_412_296_386_494_464),
        31_998: (27_515_388_797_927_424, 27_515_388_797_927_424),
        32_826: (28_957_823_454_560_256, 28_957_823_454_560_256),
        118_194: (4_505_075_699_898_580_992, 4_505_075_699_898_580_992),
        118_254: (4_509_650_773_941_092_352, 4_509_650_773_941_092_352),
        2_840_258: (353_249_199_743_949_521_027_072, 353_249_199_743_949_521_027_072),
        3_189_282: (2_834_071_598_074_508_127_240_192, 2_834_071_598_074_508_127_240_192),
        4_952_806: (3_352_099_886_504_363_589_369_856, 3_352_099_886_504_363_589_369_856),
        28_697_826: (16_521_727_953_572_188_676_450_942_976, 16_521_727_953_572_188_676_450_942_976),
        28_699_674: (16_523_855_859_450_429_417_745_022_976, 16_523_855_859_450_429_417_745_022_976),
    }
    if m in cases:
        return cases[m]

    if len(parts) == 3 and [v.width for v in parts[:2]] == [2, 3]:
        p = parts[2].prime
        if parts[2].exponent == 1 and p >= 41:
            t = p + 1
            a, b = 2 ** ceil_log(2, t), 3 ** ceil_log(3, t)
            if 2 * a + 5 * b < 9 * t:
                d = 18 * a * b * p ** 2
                return d, d if 3 * t <= 2 * a else 2 * d

    if len(parts) == 2 and parts[1].exponent == 1:
        q, a, w = parts[0].prime, parts[0].exponent, parts[0].width
        p = parts[1].prime
        c = ceil_log(q, p + 1)
        if w == 2:
            small = {3: 108, 5: 50, 7: 196, 11: 968, 13: 1352}
            d = small.get(p, 2 ** c * p ** 2)
            return d, d
        if q == 2 and p == 3 and a <= 4:
            d = 27 * w ** 2
            return d, d
        if q == 2 and p >= 19 and 2 * w <= p ** 2:
            d = 2 ** (2 * a - 2 + c) * p ** (2 if 2 * w < p else 3)
            return d, d
        if q > 2 and a == 1 and (m >= 6_400_000_000 or q >= 40_000
                                 or (q >= 43 and p < 2 * q)
                                 or (q >= 29 and p >= 4 * q)):
            d = m ** 3 if p < 2 * q else q ** (1 + c) * p ** 2
            return d, d
        if p > 2 * w and ((q == 2 and p >= 17) or p >= 12 * q + 4):
            factor = q ** (c - 1) * p ** 2
            low, high = primary(q, a)
            return factor * q ** low, factor * q ** high

    lower = upper = 1
    for part in parts:
        p = part.prime
        low, high = primary(p, part.exponent)
        lower *= p ** low
        upper *= p ** (high + ceil_log(p, 2 * (m // part.width)) - 1)
    return lower, upper


def report(m):
    parts = split(m)
    period = prod(v.height for v in parts)
    powers = " * ".join(f"{v.prime}^{v.height_exponent}" for v in parts)
    yield f"P({m}) = {period} = {powers}"
    yield f"--csv produces {2*m} points on the {m} x {period} torus."
    low, high = bounds(m, parts)
    if low == high:
        yield f"Least period = {low}."
    else:
        yield f"Proved divisibilities: {low} | least period | {high}"
        yield "The general determinant sum is omitted here due to cost. See graph-work/all-widths.md."


def digit_map(x, p):
    value, place = 0, 1
    stride = p ** (2 if p == 2 else 3)
    while x:
        x, digit = divmod(x, p)
        value += (digit * digit % p + p * digit) * place
        place *= stride
    return value


def points(m):
    """Construct two points per column at the general period P(m)."""
    parts = split(m)
    period = prod(v.height for v in parts)
    count, weights = 2, []
    for v in parts:
        cofactor = period // v.height
        weight = cofactor * pow(cofactor, -1, v.height)
        scale = v.prime ** ceil_log(v.prime, count)
        weights.append((v, weight, scale))
        count *= v.width
    for x in range(m):
        for seed in range(2):
            label, y = seed, 0
            for v, weight, scale in weights:
                row = x % v.width
                y += weight * (label + scale * digit_map(row, v.prime))
                label = label * v.width + row
            yield x, y % period


def main(args):
    if len(args) not in (1, 2) or args[1:] not in ([], ["--csv"]) or not re.fullmatch("[0-9]+", args[0]):
        raise SystemExit("Usage: python cap.py WIDTH [--csv]   (integer WIDTH >= 2)")
    try:
        m = int(args[0])
    except ValueError:
        raise SystemExit("Width is too large to parse.") from None
    if m < 2:
        raise SystemExit("Width must be at least 2.")
    if len(args) == 2:
        print("x,y")
        for x, y in points(m):
            print(f"{x},{y}")
    else:
        print(*report(m), sep="\n")


if __name__ == "__main__":
    main(sys.argv[1:])
