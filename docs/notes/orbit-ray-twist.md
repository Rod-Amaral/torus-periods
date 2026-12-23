# A secant coloring lowers the binary cost at width 34p

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

For q = 17 the clean arithmetic boundary from the mixed-order construction fails by an arbitrarily large additive amount. The following is a positive construction and a statement about the full least period L. All hypotheses are as in `orbit-ray-seam.md`. Write K = 2^(a+1), B = 17^b, t = p+1, X = 17t−K, g = B−t. If

    X ≤ 257 floor(g/16),

then

    L(34p) = p² K 17^(b+2).

Use this together with the earlier sufficient condition X ≤ 16g. For each N ≥ 1 there are powers K,B and a set of N primes p > N all satisfying the size conditions, with

    16g < X ≤ 257 floor(g/16)

and having the displayed smaller least period. In fact L₀+N < t is possible for every N, where L₀ = floor((K+16B)/33). Thus a bounded additive correction to that proposed cutoff cannot work. This statement does not determine the sharp cutoff.

## The construction

A label occupies both binary columns x = 0,1 and every field column u in F₁₇. Its two heights are chosen separately by the Chinese remainder theorem. The 17-adic height has a slot modulo B and a last digit in F₁₇. A group of 17 slots has one common prefix modulo B/17. The safety requirement for labels forbids collinear triples having a repeated label. It allows triples of three different labels.

Each ordinary label uses one private slot and the parabola digit u². It has 17 private binary heights, one per u, the same on both sides. A special group replaces a collection of these labels as follows.

* It has 17 labels, a main label, a second label and 15 further labels indexed by d = 2,…,16. Reserve one complete group of 17 slots and 16 distinct exterior slots. In the complete group refer to a slot by its digit 0,…,16 after the common prefix.
* The main label occupies slot 0 on both sides, except at x=0 and u=0,1 where it occupies slot 1. Its last digit is u² except at those two points, where it is 6.
* At x=1 the second label occupies slot 1 and the further labels occupy their respective slots d. At x=0 they each use one of the exterior slots. All have last digit u².
* Use two even binary heights A and A+K/2, plus 15 private even heights for the further labels and 15 odd heights for the main label. At u=0,1 the main label uses A on both sides. Otherwise it uses one private odd height per u on both sides. The further labels use one private even height each. The second label at x=0 always uses A+K/2. At x=1 it uses A if u²−6 is a square and A+K/2 otherwise.

This occupies 33 slots and 32 binary heights. With r ordinary labels and c special groups, the proved sufficient conditions are

    r + 33c ≤ B,     17r + 32c ≤ K,     32c ≤ K/2.

The last condition leaves room for the parity and half-height constraints. The label count is t = r+17c. The theorem uses c = floor(g/16). For g=16c the mixed-order construction requires 17t−256c binary heights. This one needs 17t−257c.

## Why the coloring works

The horizontal line of height 6 misses the entire parabola in F₁₇. The two exceptional points above u=0,1 lie on it. If two distinct parabola points at v,w are collinear with one such point above u, then

    (v−u)(w−u) = u²−6,
    (v²−6)(w²−6) = (u²−6)(v+w)².

The factor u²−6 is a nonsquare at u=0,1. The factor v+w cannot vanish, since otherwise the entire secant would be horizontal at height 6. Thus v²−6 and w²−6 have opposite quadratic characters. The corresponding two binary heights differ by K/2. The exceptional point uses one of those binary heights on the opposite side, which rules out binary collinearity. The finite-field incidences and the two colors were checked by Lean kernel reduction.

For the other triples the Lean proof uses three elementary consequences of collinearity.

1. Two points of distinct field columns in the same slot force the third to be in the same slot. The same holds for a common prefix. Once all three slots agree, the final digits satisfy the ordinary affine determinant equation.
2. Two points on opposite binary sides with the same height force the third height to agree. If the opposite heights agree modulo K/2, then the third height agrees with the point on its own side modulo K. If both sides occur, the points on the same side have equal parity.
3. A usual parabola triple within a slot repeats a column. For a repeated main label, either slot 0 forces this repetition, the two moved points force the horizontal line of height 6, or opposite parity and the common prefix rules exclude the triple. With a repeated second label, the only special incidence left within slot 1 is the secant coloring above. The exterior slots are disjoint, and the same tests exclude triples crossing between groups.

The Lean proofs separate this combinatorial check from allocation and the final assembly by the Chinese remainder theorem.

## Why these are actual periods

The single-height equivalence `SeamData.selection` identifies success on this board with the smaller value of the full least period. To show nonvacuity, select powers by the earlier first-crossing argument, writing Δ = 17B−K. Choose primes just above B−floor(32Δ/1057). This puts Δ/g close to 1057/32 = 33+1/32, strictly between 33 and 33+1/16. The short-interval prime theorem produces arbitrarily many such primes in the same pair of powers. The upper and lower bounds on the period are both included.

## Verification

The 21 incremental Lean modules from `TorusFiveArborOrbitRayTwist` through `TwistFar` prove 85 named theorems. In namespace `Torus.Duplex.Twist` the central results are `allocate`, `volume`, `enough`, `succeeds`, `many`, `arbitrarily_far` and `beyond_linear`. The axiom report is `orbit-ray-twist-axioms.txt`. This was a targeted check.
