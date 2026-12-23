# A binary saving in the exact period of three-prime widths

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

These are local AI-generated notes. The eleven new modules are named TorusFiveArborOrbitRayBlend*.lean. The [targeted axiom check](../../checks/targeted/orbit-ray-blend-axioms.txt) covers all 32 named theorems and lists only standard Lean axioms. The check used existing dependencies. No priority claim is intended.

## Exact infinite family

Let q ≥ 17 be any fixed prime, t = p+1 and m = 2qp. Write cᵣ(x) for the least nonnegative integer s with x ≤ rˢ. For p prime and p ≥ 12q+4 the independent upper bound is

    U(q,p) = p² · 2^c₂(qt) · q^(1+c_q(2t)).

There are arbitrarily large prime p with **L(m) = U(q,p)/2**. On this family the single global indicator of τ(m,n) ≥ 2qt, evaluated at every positive height n, already has least period L(m). See [half_infinitely](../../proofs/Orbit/TorusFiveArborOrbitRayBlendMany.lean). The maximum over all heights is 4qp. The level 2qt is the maximum on the progression p+p²k, and restricting the indicator to that progression is a separate operation.

## Arithmetic test

Choose integers a,b ≥ 0 and put K = 2^(a+1), B = q^b. Assume

    21K ≤ 20qB,       10qB ≤ 11K,
    K < qt,           129(qt − K + 8q) + 257 ≤ p.

[BlendRange](../../proofs/Orbit/TorusFiveArborOrbitRayBlendRange.lean) and [BlendHalf](../../proofs/Orbit/TorusFiveArborOrbitRayBlendHalf.lean) prove that these imply c₂(qt) = a+2, c_q(t) = b, c_q(2t) = b+1 and L(m) = p²Kq^(b+2). They imply the more flexible [BlendData](../../proofs/Orbit/TorusFiveArborOrbitRayBlendUpper.lean) hypotheses described next.

Assume p ≥ 12q+4, b = c_q(t), t ≤ K/2 and there is d ≥ 0 with

    129(d+8q)+257 ≤ p,      q^(b−1)+d < t,      qt ≤ K+d+1.

Use [x]₊ = max(0,x) and set

    w = [2t−B]₊,     J = floor(2(B−t)/(q−2)),     M = [2[t−J]₊−B]₊.

The remaining conditions are

    t+(q−1)w ≤ K,                  K/2 < t+(q−1)M.

Then the same exact period p²Kq^(b+2) follows, including minimality and divisibility for all periods of the global cutoff. See [BlendData.critical and BlendData.least](../../proofs/Orbit/TorusFiveArborOrbitRayBlendExact.lean).

### Why this works

The bound on d ensures that whenever τ(qp,qʲp) exceeds K, the cap lies within deficit d of qt. The [projection lemma](../../proofs/Orbit/TorusFiveArborOrbitRayDirectMix.lean) forces enough labels for the full qt. Thus only the full case needs a mixed construction. Use w labels with costs q binary slots and one q-slot each, and t−w with costs one binary slot and two q-slots each. The two budgets are K and B. The [binary exponent bound](../../proofs/Orbit/TorusFiveArborOrbitRayBlend.lean) then follows from the existing mixed construction. The ordinary upper bound handles q and p.

For the converse, at height n = (K/2)q^(b+1)p, the inequality involving M rules out τ = 2qt by the earlier counting obstruction. The three neighboring heights 2n, qn and pn attain 2qt, 2qt and 4qp respectively, by [BlendEdges](../../proofs/Orbit/TorusFiveArborOrbitRayBlendEdges.lean). The divisibility criterion for global cutoffs now gives the lower bound.

### Infinitely many primes

Normalize each of 33 powers of q by the largest power of 2 below or equal to it. Two normalized values fall in the same one of the 32 equal subintervals of [1,2). Their quotient gives a ratio x/y of powers of q and 2, different from 1, with both x/y and y/x below 33/32. Start with a large power of q divided by a power of 2, and multiply repeatedly by x/y from the appropriate side of the target interval [21/20,11/10]. The first crossing must land inside. For x > y > 0, (y+n)yⁿ ≤ yxⁿ proves that a crossing occurs. Interchange x and y for the other direction. See [BlendPair](../../proofs/Orbit/TorusFiveArborOrbitRayBlendPair.lean), [BlendCross](../../proofs/Orbit/TorusFiveArborOrbitRayBlendCross.lean) and [BlendPower](../../proofs/Orbit/TorusFiveArborOrbitRayBlendPower.lean).

Thus one may take qB/K in that interval with arbitrarily large B. For s = floor(K/q), [short_prime](../../proofs/Orbit/TorusFiveArborOrbitRaySmallPrime.lean) from Mathlib's weak prime number theorem supplies a prime p > s with 1024q(p−s) ≤ s for all sufficiently large s. This gives the required arithmetic inequalities. The existence argument supplies no practical upper bound for the first such prime.
