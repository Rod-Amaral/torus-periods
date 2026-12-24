"""Finite checks for the width-125 appendix. Run with Python 3.9 or later."""
from functools import cache
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise SystemExit("Run without -O so that all assertions are checked.")

K = range(5)
S = range(1, 5)
lines = [(s, b, tuple((s*i+b) % 5 for i in K)) for s in S for b in K]


def field_tests():
    sets = [a for k in S for a in combinations(K, k)] + [tuple(K)]
    for a, b in product(sets, repeat=2):
        assert len({(x+y) % 5 for x in a for y in b}) >= min(5, len(a)+len(b)-1)
    profiles = set()
    for x in sets:
        n = len(x)
        if n < 2:
            continue
        for y in product(K, repeat=n):
            high = []
            for s in K:
                t = [(b-s*i) % 5 for i, b in zip(x, y)]
                high.append(max(t.count(a) for a in K))
            used = sum(c >= 2 for c in high)
            if n == 5 and used <= 3:
                assert used == 1
            if max(high[1:]) > 2:
                continue
            if len(set(y)) > 1:
                assert sum(c >= 2 for c in high[1:]) >= n-1
            if high[0] <= 2:
                assert used >= [0, 0, 1, 3, 4, 5][n]
            if n == 5:
                v = tuple(y.count(c) for c in K)
                profiles.add(v)
                assert sorted(c for c in v if c) in ([5], [1, 4], [2, 3], [1, 2, 2])
                if max(v) == 2:
                    z = v.index(1)
                    t = y.index(z)
                    assert (sum(c for c in K if v[c] == 2)-2*z) % 5 == 0
                    assert all(y[j] == y[(2*t-j) % 5] for j in K)
    assert len(profiles) == 55
    return sorted(profiles)


def column(v):
    """Necessary conditions on the nonempty columns of a projection."""
    k = sum(n > 0 for n in v)
    if k <= 2:
        return True
    if sum(v) > 6:
        return False
    if k == 3:
        return True
    if k == 5:
        return max(v) == 1
    doubles = [i for i in K if v[i] == 2]
    return (max(v) <= 2 and
            (len(doubles) < 2 or (sum(doubles)-2*v.index(0)) % 5 == 0))


def profiles(rows):
    # Bit j denotes row vector rows[j]. A mask keeps all permitted next rows.
    @cache
    def mask(pre, c):
        return sum(1 << j for j, r in enumerate(rows)
                   if column(pre + (r[c],) + (0,)*(4-len(pre))))

    def grow(A):
        n = len(A)
        if n == 5:
            yield A
            return
        take = (1 << len(rows))-1
        for _, _, y in lines:
            take &= mask(tuple(r[c] for r, c in zip(A, y)), y[n])
            if not take:
                return
        while take:
            bit = take & -take
            yield from grow(A + (rows[bit.bit_length()-1],))
            take -= bit

    for r in [(5, 0, 0, 0, 0), (4, 1, 0, 0, 0),
              (3, 2, 0, 0, 0), (1, 2, 0, 0, 2)]:
        yield from grow((r,))


def seen(A, i, c):
    return sum(any(A[j][(c+s*(j-i)) % 5] for j in K if i != j) for s in S)


def good_pair(V):
    def crowded(v):
        return sum(x >= 3 for x in v) >= 3 or v.count(4) >= 2
    return any(sum(h) >= 11 and sum(l) >= 8 and
               (crowded(h) or crowded(l) or min(h+l) >= 2)
               for i, h in enumerate(V) for j, l in enumerate(V) if i != j)


def possible(system):
    """Equations w dot X in B over F_5. Eliminate a pivot for each b in B."""
    if not system:
        return True
    w, B = min(system, key=lambda e: len(e[1]))
    p = next(i for i, a in enumerate(w) if a)
    for b in B:
        step = []
        for u, C in system:
            if u == w and C == B:
                continue
            a = (u[p] * pow(w[p], -1, 5)) % 5
            v = tuple((x-a*y) % 5 for x, y in zip(u, w))
            D = {(c-a*b) % 5 for c in C}
            if not D or (not any(v) and 0 not in D):
                break
            if any(v):
                step.append((v, D))
        else:
            if possible(step):
                return True
    return False


def lift_test(A):
    cells = [(i, c) for i in K for c in K if A[i][c]]
    assert all(seen(A, i, c) == 4 for i, c in cells if A[i][c] >= 2)
    for R in product((1, 2), repeat=5):
        def offsets(i, c):
            if A[i][c] == 1:
                return (0,)
            r = R[i] if A[i].index(2) == c else 2*R[i]
            return (-r, r, 0) if A[i][c] == 3 else (-r, r)

        system = []
        for s, b, y in lines:
            for i, j, k in combinations([u for u in K if A[u][y[u]]], 3):
                w = [0]*(5+len(cells))
                forbidden = {0}
                for u, a in [(i, j-k), (j, k-i), (k, i-j)]:
                    w[u] = -s*a
                    w[5+cells.index((u, y[u]))] = a
                    carry = (s*u+b)//5
                    forbidden = {(t+a*(carry+s*d)) % 5 for t in forbidden
                                 for d in offsets(u, y[u])}
                system.append((tuple(t % 5 for t in w), set(K)-forbidden))
        assert not possible(system)


def profile_tests(rows):
    exception = ((3, 2, 0, 0, 0),) + ((2, 1, 2, 0, 0),)*4
    stats = [0]*6
    for A in profiles(rows):
        stats[0] += 1
        for s in S:
            if all(sum(A[i][(s*i+b) % 5] for i in K) == 5 for b in K):
                assert len(set(A)) == 1
                stats[1] += 1
                break
        if any(5 in r for r in A):
            continue
        stats[2] += 1
        for i, r in enumerate(A):
            for c, m in enumerate(r):
                if m >= 3:
                    assert m+seen(A, i, c) >= 6
        if max(map(max, A)) == 2:
            stats[3] += 1
            lift_test(A)
            continue
        V = list(zip(*A))
        assert any(max(v) >= 3 and sum(x >= 2 for x in v) >= 3 for v in V)
        if max(A[0]) >= 3 and max(map(sum, V)) <= 17:
            if A == exception:
                stats[4] += 1
                lift_test(A)
            else:
                assert good_pair(V)
                stats[5] += 1
    assert stats == [8641, 4, 779, 11, 1, 625]
    print("Profiles, balanced, varying rows, all 221, exception, selected pair:", *stats)


def mass_test():
    def options(n):
        return [tuple(sum(x >= t for x in a) for t in range(6))
                for a in combinations_with_replacement(range(6), 5) if sum(a) == n]
    levels = [(1, 3, 3), (2, 2, 3), (2, 4, 1),
              (3, 2, 2), (3, 3, 1), (4, 1, 2)]
    U, V = options(11), options(8)
    assert len(U) == 19 and len(V) == 14
    for a, b, c in product(U, V, V):
        assert any(min(a[i], b[j], c[k]) > 0 and a[i]+b[j]+c[k] >= 7
                   for i, j, k in levels)
    print("Bucket triples:", len(U), "*", len(V), "*", len(V))


if __name__ == "__main__":
    rows = field_tests()
    print("Row vectors:", len(rows))
    profile_tests(rows)
    mass_test()
    print("All checks passed.")
