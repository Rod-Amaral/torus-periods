# Simultaneous savings for every fixed base

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

The [first check](../../checks/targeted/orbit-ray-orbit-axioms.txt) covers 27 theorems. The [interval check](../../checks/targeted/orbit-ray-intervals-axioms.txt) covers nine more. These are targeted incremental checks using existing dependencies and only standard Lean axioms.

## Statement

Fix **any** integer r ≥ 2. In particular there is no condition on how many prime factors r has, their exponents or their spacing. Let cₗ(x) be the least nonnegative integer j with x ≤ lʲ. Define

    G(r) = product over primes l | r of l^cₗ(64r).

Among all primes q > r there is an exceptional set of size at most the number of positive divisors of G(r). For every q outside that set there exists an integer B > 0 and arbitrarily large integers k with the following property.

For **every** integer A ≥ 1 and **every** prime p with

    0 < r(p+1)−q^(k+1) ≤ q^(k+1)/(B q^A)

we have p > 2rqᴬ, c_q(p+1) = k+1, c_q(r(p+1)) = k+2 and simultaneously for 1 ≤ a ≤ A,

    v_q L(rqᵃp) = v_q L(qᵃ) + k.

The q exponent in the independent upper bound is one larger. In particular, q times the least period divides that upper bound. See [intervals](../../proofs/Orbit/TorusFiveArborOrbitRayOrbitIntervals.lean). For every fixed A, [prime_in_window](../../proofs/Orbit/TorusFiveArborOrbitRayOrbitPrime.lean) ensures the interval contains primes tending to infinity as k grows, by Mathlib's weak prime number theorem.

For a = 1 this is **v_q L(rqp) = 1+c_q(p+1)**. See also [cofinite_middle and unbounded_any_base](../../proofs/Orbit/TorusFiveArborOrbitRayOrbitEvery.lean) and [simultaneous_powers](../../proofs/Orbit/TorusFiveArborOrbitRayOrbitFinite.lean) for direct existence statements. These generalize the [earlier result with a spacing condition](orbit-ray-grove.md). The argument does not identify the exceptional primes, give effective bounds for B or k, or determine the other factors of L.

## A bounded list of possible obstructions

Put t = p+1, C = q^(k+1), d = rt−C > 0. For a common integer x with 2 ≤ x ≤ t−d and t ≤ 64x let

    H(r,x) = product over primes l | r of l^(vₗ L(Mₗ) + cₗ(x) − 1),

where Mₗ is the full power of l dividing r. Suppose 129(d+8r)+257 ≤ p. Assume the large prime and size conditions in [save_of_gap](../../proofs/Orbit/TorusFiveArborOrbitRayOrbitSave.lean).

A labeling of size u on r by h means u labels, each appearing r times, with any collinear triple of distinct indices using three different labels. The property is monotone as the number of labels decreases.

If the claimed exponent or rounding identities fail, some divisor z of G(r) has the following two properties on r by H(r,x)z.

* A labeling of size t−d exists.
* A labeling of size t+qᴬd does not exist.

To see this, [the height decomposition](orbit-ray-castle.md) reduces the exponent upper bound to amplifying complementary sizes τ(rp,sp) above C, with p and q coprime to s. The [period bound](../../proofs/Orbit/TorusFiveArborOrbitRayOrbitUpper.lean) allows us to replace s by a divisor of H(r,x)G(r) dividing s, with no change in that value. Projecting each primary component forces H(r,x) to divide the reduced height. The [linear projection theorem](../../proofs/Orbit/TorusFiveArborOrbitRayLinearLabels.lean) gives at least t−d full labels there. See [compressed](../../proofs/Orbit/TorusFiveArborOrbitRayOrbitCanonical.lean).

If t+qᴬd labels are also available, use u = t−d and v = d in the mixed construction at any a ≤ A. It needs u+vqᵃ ≤ t+qᴬd complementary labels and ur+v ≤ C labels on the q-power component. By divisibility this handles the original s. Thus [upper_from_gap](../../proofs/Orbit/TorusFiveArborOrbitRayOrbitClear.lean) gives the upper bound simultaneously, and the known lower bound matches.

The important point is that the **same list of heights** H(r,x)z controls every nearby prime p and every candidate q with these size conditions. At any one height the two labeling properties cannot hold for two disjoint intervals of label counts.

## Synchronizing twice

Suppose a finite set S of primes q > r violates the interval statement. We show that its size is bounded by the number of divisors of G(r).

1. Apply [simultaneous power approximation](../../proofs/Orbit/TorusFiveArborOrbitRayOrbitRare.lean) to obtain y > 2 with a positive power C_q of each q in [y/2,2y]. These are distinct integers. This first step puts all scales in one range and leaves a positive minimum separation.
2. Apply the same pigeonhole argument again. It supplies arbitrarily large Z such that Z and a power qⁱ of each q differ by a factor at most 1+1/(32y) in either direction. Thus the powers C_q qⁱ are within Z/16 of C_q Z. The centers C_q Z remain separated by at least Z. The second use of approximation is what keeps the separation at arbitrarily large scales.
3. For each q in S apply failure of the interval property with B = 8192r²y. It gives failures at every sufficiently large exponent, in particular at C_q qⁱ, with a possibly different A and p for each q. Choose Z above all finitely many thresholds. See [many_fail](../../proofs/Orbit/TorusFiveArborOrbitRayOrbitInterval.lean) and [simultaneous_streams](../../proofs/Orbit/TorusFiveArborOrbitRayOrbitStreams.lean).
4. With x = floor(yZ/(4r)), all the label intervals from the first part satisfy the same conditions on x. After multiplication by r, each lies within Z/4 of its respective center C_q Z. See [scale_sample](../../proofs/Orbit/TorusFiveArborOrbitRayOrbitSample.lean). Therefore these intervals are disjoint, and the associated divisors z of G(r) are distinct. See [compatible](../../proofs/Orbit/TorusFiveArborOrbitRayOrbitBlocked.lean).

The resulting injection proves the claimed finite exception bound. The proof uses elementary simultaneous approximation, so it needs no assumption of independence of logarithms. The interval implication itself comes from this counting argument. The prime number theorem is used to guarantee primes in the resulting intervals for each fixed A.
