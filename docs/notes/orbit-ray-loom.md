# Secant colorings for every prime q ≥ 17

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Use `SeamData` from `orbit-ray-seam.md`. In particular p,q are prime, q ≥ 17, t = p+1, B = q^b, K = 2^(a+1), g = B−t ≥ 0, X = qt−K > 0, 10B ≤ 11t and p ≥ 129(X+8q)+257.

## An arithmetic range with the smaller period

The following sufficient condition works for every such q.

    X ≤ ((q−1)²+1) floor(g/(q−1))
        implies L(2qp) = p² K q^(b+2).

Use it alongside the earlier bound X ≤ (q−1)g. For each fixed prime q ≥ 17 and each N ≥ 1, some pair of powers K,B admits N primes p>N satisfying all hypotheses with

    (q−1)g + N < X ≤ ((q−1)²+1) floor(g/(q−1)).

Thus the old boundary can fail by an arbitrarily large additive amount for **every** fixed q in this range. These are periods of the whole sequence. The unresolved interval above this new sufficient condition still requires further work.

## A finite geometry problem giving stronger bounds

The proof takes as input a subset H of F_q of size h≥1, one point (u,f(u)) above each u in H, and a binary coloring of the usual parabola (v,v²). The hypotheses in `Loom.Scheme` are

- all parabola points with coordinates v in H have color 1,
- the h chosen points form an arc, so no three lie on a line,
- every secant joining two chosen points avoids the parabola,
- every secant of the parabola through any chosen point has endpoints of opposite colors.

Such data give the stronger arithmetic sufficient condition

    X ≤ ((q−1)² + h−1) floor(g/(q−1)).

This follows from the construction in `orbit-ray-twist.md`, using H for the moved points and f for their final digits. A group of q labels uses 2q−1 slots and 2q−h binary heights. With r ordinary labels and c groups the Lean allocation requires r+(2q−1)c ≤ B, qr+(2q−h)c ≤ K and 4qc ≤ K/2. For c = floor(g/(q−1)) and r=t−qc the first and third inequalities follow from the hypotheses, and the second is the displayed test.

## Two points for every odd prime

Choose D with both D and 1−D nonsquares. To see it exists, take any nonsquare d. If no such D exists, the map x ↦ 1−dx sends the finite set of nonzero squares into itself. It is injective and misses 1, a contradiction.

Take H = {1,−1}, f(u)=D and color v by whether v²−D is nonsquare. The horizontal line at height D misses the whole parabola. A parabola secant through (u,D) satisfies

    (v²−D)(w²−D) = (u²−D)(v+w)².

The right hand side is a nonsquare, forcing opposite colors. In Lean this uses Euler's criterion over the finite field. The geometric construction works for any odd prime, whereas the period theorem uses the existing q ≥ 17 bounds.

## Four points for q=17

In F₁₇ another valid choice is

    (0,1), (1,0), (2,3), (9,4)

with color 1 on the parabola at 0,1,2,3,4,5,6,9,12,13 and color 0 elsewhere. Lean checked all the required incidences by kernel reduction. The resulting range is X ≤ 259 floor(g/16), compared with 257 floor(g/16) for two moved points. For every N some pair of powers admits N primes above N with 257g < 16X and X ≤ 259 floor(g/16), so the four-point construction genuinely extends the exact range.

## Verification

The 26 incremental Lean modules from `TorusFiveArborOrbitRayLoom` to `LoomStronger` include the generic construction `Loom.Scheme.enough`, existence `Loom.two_points`, the all-prime arithmetic theorem `Loom.least`, the infinite families `Loom.many` and `Loom.many_four`, and the four-point theorem `Loom.four`. Their namespace is `Torus.Duplex.Loom`. The axiom report for 101 named theorems is `orbit-ray-loom-axioms.txt`.
