# An unbounded saving with any number of prime factors

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

The [targeted check](../../checks/targeted/orbit-ray-grove-axioms.txt) covers all 27 named theorems in the twelve new TorusFiveArborOrbitRayGrove modules using existing dependencies. Only standard Lean axioms occur. No priority claim is intended.

## Results

Use cₗ(x) for the least nonnegative integer j with x ≤ lʲ. Fix r ≥ 2. For each prime l dividing r let Mₗ be its full prime power in r and Rₗ the product of those Mᵤ with u < l. Suppose **Rₗ < l for every l**. This includes all prime powers and products of two distinct primes. Appending a prime larger than r preserves the hypothesis.

For arbitrarily large prime q > r, for **every** a ≥ 1 and arbitrarily large prime p > 2rqᵃ, put t = p+1. The [unbounded_prime theorem](../../proofs/Orbit/TorusFiveArborOrbitRayGroveInfinite.lean) gives

    v_q L(rqᵃp) = v_q L(qᵃ) + c_q(t) − 1,
    c_q(rt) = c_q(t) + 1.

Thus the q exponent is the lower endpoint, one below the usual upper endpoint. The same choice of q works for every a, with p allowed to depend on a. For a = 1 the exponent is simply 1+c_q(t).

For m coprime to p, the independent product bound at width mp in this range is

    U(m,p) = p² · product over primes l | m of l^(vₗ L(Mₗ) + cₗ((m/Mₗ)t) − 1),

where Mₗ is now taken in m. Earlier project work proves that L(mp) divides U(m,p). On the new examples qL(rqᵃp) divides U(rqᵃ,p), see [product_gap](../../proofs/Orbit/TorusFiveArborOrbitRayGroveProduct.lean).

In particular for **each** n ≥ 3 the ratio U(m,p)/L(mp) is unbounded on squarefree widths mp with exactly n prime factors, including arbitrarily large p for each fixed gap bound. See [many_prime_factors](../../proofs/Orbit/TorusFiveArborOrbitRayGroveAll.lean). This is an exact result for the specified q exponent. It leaves the other small prime exponents open.

## Why the required prime ranges occur simultaneously

The proof uses the [arithmetic transfer argument](orbit-ray-castle.md). For each l we need sufficient spare space above t in the next power of l, plus room below t before the previous power. We arrange both by synchronizing the powers. Only elementary pigeonholing is needed for simultaneous approximation.

1. For a positive integer x let j = floor(logₗ x). Give x the color floor(wx/lʲ) for an integer w > 0. This lies between w and wl−1. For a base b ≥ 2, color powers of b simultaneously for the finitely many l. Taking powers with exponents spaced by N+1, the infinite pigeonhole principle gives two of equal color. Their quotient is bᵏ with k > N. For each l there is an integer jₗ ≥ 0 for which bᵏ/l^jₗ and its reciprocal are at most 1+1/w. See [matching](../../proofs/Orbit/TorusFiveArborOrbitRayGrovePair.lean). The argument needs no independence conjecture about logarithms.
2. First use b = 2 and w = 256r, obtaining arbitrarily large y = 2ⁿ close to a power of each l. Use [short_prime](../../proofs/Orbit/TorusFiveArborOrbitRaySmallPrime.lean) from Mathlib's weak prime number theorem just above (r+1)y. This gives arbitrarily large prime q with q/((r+1)l^i) and its reciprocal bounded by 1+1/(64r) for a suitable i at each l. See [ready_prime](../../proofs/Orbit/TorusFiveArborOrbitRayGroveFirst.lean).
3. Now use b = q and w = 64r. The product estimate gives C = q^(k+1) close to (r+1)lʲ simultaneously, within a factor 1+1/(16r) in both directions. Fix a ≥ 1. Take p prime just above floor(C/r), using the short prime theorem with parameter 128r²qᵃ. Then D = rt−C is positive and 64r²qᵃD ≤ C. We can require p to exceed all fixed thresholds, including 4096r+2048, 12q+4 and 2rqᵃ.
4. Both r(t−D) and r(t+qᵃD) are within a factor 1+1/(4r) of (r+1)lʲ in both directions. Thus lʲ < t−D and r(t+qᵃD) ≤ (r+2)lʲ. Since 2Rₗ ≤ r and Rₗ+1 ≤ l, we obtain

       Rₗ(t+qᵃD) ≤ l^(j+1) ≤ l^cₗ(t−floor(D/(r/Mₗ))).

   See [scale_fit](../../proofs/Orbit/TorusFiveArborOrbitRayGroveWidth.lean) and [many_fit](../../proofs/Orbit/TorusFiveArborOrbitRayGroveFits.lean).
5. In the mixed construction use v = D, u = t−D. The required capacities are at most t+qᵃD on r and at most C on qᵃ. The transfer argument gives v_q L(rqᵃp) = v_q L(qᵃ) + k. Finally qᵏ < t ≤ C < rt ≤ qC. This proves the claimed rounding identities.

The infinite-family proof gives existence without a practical bound on the first prime witness. The arithmetic criterion itself is finite and uses only powers and integer comparisons.
