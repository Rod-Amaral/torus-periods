# The middle prime exponent at width 2qp

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

The [targeted check](../../checks/targeted/orbit-ray-relief-axioms.txt) covers all 24 named theorems in the twelve new TorusFiveArborOrbitRayRelief modules. It used existing dependencies and found only Lean's standard axioms.

Let q ≥ 17 be prime, p ≥ 12q+4 be prime, t = p+1 and m = 2qp. Write cᵣ(x) for the least nonnegative s with x ≤ rˢ. Set A = 2^c₂(t), B = q^c_q(t), D = max(0,2t−B) and let e be the exponent of q in L(m).

## One rounding rule with a narrow exception

The [main statement](../../proofs/Orbit/TorusFiveArborOrbitRayReliefMain.lean) gives

    e = 1 + c_q(2t)               unless 0 < qD < 5t.

Inside that interval the only alternative is e = 1 + c_q(t), exactly one smaller. The interval lies just above B/2. For every fixed prime q ≥ 257 there are arbitrarily large prime p with

    3t/5 ≤ qD ≤ 3t/4,             e = 1 + c_q(t) = c_q(2t).

Thus the order of the possible relative error D/t in the rounding threshold is genuinely 1/q. See [large_sharp](../../proofs/Orbit/TorusFiveArborOrbitRayReliefScale.lean). This gives an order bound on the location of exceptions. The statement says nothing about their natural density.

For any prime q > 2 in the same p range, [odd_drop](../../proofs/Orbit/TorusFiveArborOrbitRayReliefDrop.lean) gives a sufficient arithmetic rule inside the exceptional interval. If D > 0 and

    129(D+16)+257 ≤ p,           A/2 + D < t,           t+(q−1)D ≤ A,

then e = 1 + c_q(t). For q ≥ 257 and p ≥ 16q+4, a convenient subcase is 21K ≤ 20B, 10B ≤ 11K for a power K of two with K ≥ 2, and 0 < qD ≤ 3t/4. See [matched_drop](../../proofs/Orbit/TorusFiveArborOrbitRayReliefLarge.lean).

## An unbounded gap in the product bound

The [factor bounds](../../proofs/Orbit/TorusFiveArborOrbitRayReliefBracket.lean) give

    p² A q B  divides  L(2qp)  divides  U(q,p) = p² · 2^c₂(qt) · q^(1+c_q(2t)).

For **each** fixed prime q ≥ 17 and arbitrarily large prime p, each of the following is possible along a separate sequence.

1. L = U.
2. 2L = U.
3. qL divides U and the exponent of q in U/L is exactly one.

See [choices and unbounded_product_gap](../../proofs/Orbit/TorusFiveArborOrbitRayReliefChoices.lean). In particular U/L is unbounded on squarefree widths with exactly three prime factors. The third case leaves a binary factor undecided. The result concerns the least period over all heights. It is separate from the [loss of information in a progression peak](orbit-ray-west.md), which concerns heights p+p²k.

## Proof

If B ≥ 2t the bounds agree at q. Otherwise the bounds leave the two consecutive exponents 1+c_q(t) and 2+c_q(t). Put b = c_q(t) and J = floor(2(B−t)/(q−2)). For qD ≥ 5t, the inequality (q−2)J ≤ 2(t−D) gives 2J ≤ D, then

    (q−1)(D−2J) ≥ qD − D − 4(t−D) − 2J ≥ t.

At height A qB p the earlier [packing obstruction](../../proofs/Growth/TorusFiveInkFormula.lean) therefore requires A ≥ 2t for a cap of size 2qt, which is impossible. Multiplying the height by q gives the required cap. This strict increase forces q^(b+2) to divide every period by the existing height jump lemma. See [odd_window](../../proofs/Orbit/TorusFiveArborOrbitRayReliefWindow.lean).

For the sufficient condition in the opposite direction, a binary section of size greater than B is within deficit D of 2t. The earlier [conic and transfer results](../../proofs/Orbit/TorusFiveArborOrbitRayDirectMix.lean) make this section full because the preceding power A/2 is too small to hold t−D labels. Use D labels costing q binary slots and one q-slot each, and t−D labels costing one binary slot and two q-slots each. These use t+(q−1)D and B slots respectively. The resulting amplification bound works at every height and meets the lower bound.

To produce the infinite sequences, the first case comes from [EdgeData](../../proofs/Orbit/TorusFiveArborOrbitRayBandOccur.lean) and the second from the [binary saving](orbit-ray-blend.md). For the third, choose arbitrarily large powers B = q^(b+1) and K = 2^(a+1) with 21K ≤ 20B and 10B ≤ 11K using the same elementary power approximation. Put y = floor(B/2). The weak prime number theorem in Mathlib supplies p slightly above y with 2048q(p−y) ≤ y, giving [the saving for each fixed q](../../proofs/Orbit/TorusFiveArborOrbitRayReliefMany.lean). A shift by floor(y/(16384q)) gives the additional bound qD ≥ t/16384 for those q, see [large_omission](../../proofs/Orbit/TorusFiveArborOrbitRayReliefSharp.lean). For q ≥ 257 shift instead by x = floor(y/(3q)) and take y+x < p with 512q(p−y−x) ≤ y+x. This puts qD between 3t/5 and 3t/4 as required.
