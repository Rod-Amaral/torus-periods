# A third color for the three-prime transition

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Use `SeamData` from `orbit-ray-seam.md`. Here p and q are prime, q≥17, t=p+1, B=q^b, K=2^(a+1), g=B−t≥0, X=qt−K>0, 10B≤11t and p≥129(X+8q)+257.

## An exact extension at width 118p

For q=59, the following condition suffices.

    X ≤ 58g + 6 floor(g/58)
        implies L(118p) = p² K 59^(b+2).

Each N≥1 admits N primes p>N on a single pair K,B satisfying the hypotheses together with

    58g + 4 floor(g/58) + N < X ≤ 58g + 6 floor(g/58).

This improves the previous general three-center construction available here from `orbit-ray-circle.md`. Optimality of the new cutoff is open.

## A general sufficient condition

A `Triad.Scheme` consists of h≥3 points (u,f(u)) above distinct active columns u in F_q and a coloring C of the parabola v↦(v,v²) by 0,1,2. Require no three chosen points collinear, every line through two chosen points disjoint from the parabola, and every secant through a chosen point joining two differently colored parabola points. All active columns receive color 1. Under these assumptions the sufficient condition is

    X ≤ (q−1)g + 2(h−3) floor(g/(q−1))
        implies L(2qp) = p² K q^(b+2).

At q=59 use (0,1), (18,58), (54,44), (43,46), (24,11), (5,30). The following color classes work, with every other column receiving color 0.

    C=1   0,2,5,10,13,14,15,17,18,19,20,22,24,25,28,41,43,54
    C=2   6,7,16,21,23,27,30,31,34,35,37,38,39,40,44,46,48,58

To certify the coloring efficiently, for each chosen point (u,f) and v≠u check the second intersection w=(uv−f)/(v−u) with the parabola. The check applies to all v with w≠v. It uses Lean kernel reduction.

## Construction

Retain the two orientations and the q-adic assignment in `orbit-ray-duet.md`. In each orientation reserve four binary heights congruent modulo K/4 and distinguish their indices 0,1,2,3 in order of increasing height. A main label at active columns uses index 0. Its associated label uses index 1 at the side opposite the parabola coloring, and index C(v) on the colored side. Index 3 remains unused. A triple across both sides containing two of these heights on opposite sides must have its third height in the same group of four. Its index has the same parity as the index on its own side. If the opposite-side index is 0, the two same-side indices coincide, since 0 and 2 have matching parity and 1 is the only odd index used. These facts replace the two-height constraint in the earlier proof.

Each group of q+1 labels takes 2q slots and 2(q−h)+8+(q−3)=3q+5−2h binary heights. With c=floor(g/(q−1)), s=g−(q−1)c, r=t−g−2c, the ordinary labels use r+2s more slots and qr+s more binary heights. The total is qt−(q−1)g−2(h−3)c. The hypotheses imply the reserve 8qc≤K/4 for the parity assignment.

## Verification

The 30 files with prefixes `TorusFiveArborOrbitRayTriad` and `TorusFiveArborOrbitRayTrio` passed targeted Lean checks with warnings as errors. See `TrioAssembly` for `Torus.Duplex.Trio.volume`, `TrioExact` for `enough` and `least`, `TrioSix` for `least59`, and `TrioMany` for `many` and `many59`. All 133 named theorem checks in `TorusFiveArborOrbitRayTriadCheck.lean` reported only standard Lean axioms, recorded in `orbit-ray-triad-axioms.txt`.
