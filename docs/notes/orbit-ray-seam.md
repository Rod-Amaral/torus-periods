# A single transition for width 2qp

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

The following statements concern the full least period L, for every input height. Fix a prime q ≥ 17, nonnegative integers a,b, K = 2^(a+1), B = q^b and Δ = qB − K. For a prime p write t = p+1. The hypotheses of `SeamData` are

- K < qt, t ≤ B and 10B ≤ 11t,
- 129(qt − K + 8q) + 257 ≤ p.

Set C(p) = p² K q^(b+2). The ordinary product upper bound U(p) equals 2C(p) in this range. The following two cutoffs depend on q,a,b alone.

    L₀ = floor((K + (q−1)B) / (2q−1))
    L₁ = floor((K + (q−1)B + 4(q−1) floor(max(B−L₀−1,0)/(q−2))) / (2q−1))

There is an integer R with L₀ ≤ R ≤ L₁ such that, for **every** p in this range,

    L(2qp) = C(p) if p+1 ≤ R
             2C(p) otherwise.

In particular the answer is C(p) for t ≤ L₀ and 2C(p) for t > L₁. The remaining interval is short,

    (2q−1)(q−2) max(L₁−L₀−1,0) < 2Δ.

For any individual p the following tests can be a little stronger. Write g = B−t and X = qt−K.

- If X ≤ (q−1)g then L(2qp) = C(p).
- If X > (q−1)(g + 4 floor(g/(q−2))) then L(2qp) = 2C(p).

The first test is necessary and sufficient for the smaller answer when g < q−2, when Δ ≤ (2q−1)(q−2), when floor(L₀/2) = floor(L₁/2), or whenever there is no prime r with L₀ < r+1 ≤ L₁. Otherwise some possible transitions remain open. No use of primality tests for large intervals is needed for either displayed sufficient inequality.

## Reason

The q and p exponents follow from height comparisons. For the binary exponent, the arithmetic size condition lets the near-maximal arc theorem force q^(b+1) into every relevant height for the smaller width qp. Thus it suffices to attain 2qt at the **single** height K q^(b+1) p. At that height this is exactly the existence of t labels on the board of width 2q, height K q^(b+1). The board is independent of p and removing labels preserves it. This proves monotonicity of the transition. It does not evaluate that board by search.

For sufficiency we use the mixed-order construction, with t−g labels in one order and g in the other. For necessity, in each binary slice keep one integer z counting exceptional branches of the q-ary tree. If s rows are constant in their first b q-adic digits, one gets simultaneously

    t ≤ s+2z,    t+(q−2)z ≤ B.

Indeed, at a non-leaf with at most two rows one may use z = 1. At a node with at least three rows the next digits of each individual row are fixed, so the node splits into q children and their z values add. This gives z ≤ floor(g/(q−2)). As a result at least 2t−B−4 floor(g/(q−2)) constant slots coincide across the two slices. The existing binary cost lemma for q ≥ 17 charges q−1 extra heights per such slot. Keeping z integral improves the error term, particularly for small g.

## Both answers occur near the same powers

For each prime q ≥ 17 and every N ≥ 1 there are a,b and two sets of N primes S,T all satisfying `SeamData` at these same a,b. Every p in S gives C(p) and every r in T gives 2C(r). Moreover N ≤ p < r and N(r−p) ≤ p, and both primes give identical values of all four ceilings

    ceil(log₂(t)), ceil(log_q(t)), ceil(log₂(qt)), ceil(log_q(2t)).

In fact the first set satisfies 8(qt−K) ≤ Δ, the second satisfies 8(qB−qt) ≤ Δ. To obtain these powers, use elementary pigeonhole approximation of powers and then a first crossing to get K ≤ dΔ ≤ 2K with d arbitrarily large. Primes in short intervals near K/q and (K + 15Δ/16)/q give the two sets. The prime existence argument uses the earlier Lean proof via the weak prime number theorem. Thus the split occurs infinitely often for each fixed q, and rounding only those four logarithms cannot specify the binary exponent.

## Verification

The 17 modules `TorusFiveArborOrbitRaySeam*.lean` through `SeamSpan` were checked incrementally in Lean. In namespace `Torus.Duplex.Ridge.Palette` the main results are `SeamData.selection`, `SeamData.threshold`, `SeamData.arithmetic`, `SeamData.sharp`, `SeamData.rounded`, `cutoff_relative`, `Window.intervals` and `Window.separate`. The axiom report for the 53 declarations is `orbit-ray-seam-axioms.txt`. This was a targeted check. The undetermined band has not been eliminated.
