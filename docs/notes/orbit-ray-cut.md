# A single arithmetic cutoff rule for widths with two prime factors

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This note continues [the one-bit result](orbit-ray-signal.md). These observations always apply to every positive height. None of the periodicity assertions in this note is restricted to the progression $p+p^2k$. No priority claim is intended.

## The rule

Let $q<p$ be primes, $a\ge1$, $Q=q^a$ and $m=Qp$. Suppose either $a=1$ or $p>2Q$. At height $n$, compare the maximum with this explicitly specified number.

$$
h(n)=
\begin{cases}
2Qp & p^2\mid n,\\
Q(p+1) & p^2\nmid n,\ q\mid n,\\
p+1 & p^2\nmid n,\ q\nmid n.
\end{cases}
$$

The [binary sequence](../../proofs/Orbit/TorusFiveArborOrbitRayCutArithmetic.lean) $\mathbf1_{\{\tau(m,n)\ge h(n)\}}$ has **exactly the same periods** as $\tau(m,n)$. Its least period is therefore $L(m)$. The threshold uses only the prime factors and divisibility. The truth values still involve a torus problem. In particular this is a reduction of the data needed to recover the period.

A more general hypothesis also works. Take distinct primes $q,p$ with $p$ odd, and assume every nonfull value of $\tau(Q,n)$ is at most $p$. Call this condition (S). It holds in both ranges above by the [prime maximum values and upper bound](../../proofs/Orbit/TorusFiveArborOrbitRayCutPlanes.lean).

To see why $p^2$ is forced, note that the test succeeds at $p$ but fails at every multiple of $p^2$ coprime to $q$. If $p^2\nmid T$, some height $p+kqT$ is such a multiple, [contradicting periodicity](../../proofs/Orbit/TorusFiveArborOrbitRayCutMark.lean). Thus a period preserves the branch where $p^2\mid n$. Full attainment is possible only on that branch. The shift therefore preserves the full cutoff $2Qp$, which also forces $q\mid T$.

The $p$-exponent is then sufficient by (S). Indeed, a smaller complementary maximum can be used as at most $p$ labels, while the largest is tested directly by the full cutoff. For the $q$-exponent the complementary values are $2,p+1,2p$. Only $p+1$ needs the additional test. On that layer, when $v_q(n)\ge v_q(T)$, a shift to an arbitrarily high $q$-power in the same class forces the [middle cutoff](../../proofs/Orbit/TorusFiveArborOrbitRayCutMarked.lean) to hold already at $n$. This certifies the missing amplification.

## Fixed cutoffs

Even without varying the threshold with height, [the pair of cutoffs](../../proofs/Orbit/TorusFiveArborOrbitRayCutDual.lean)
$$
2Qp,\qquad Q(p+1)
$$
is sufficient under (S). In the two ranges stated at the start, [one of these two alone](../../proofs/Orbit/TorusFiveArborOrbitRayCutSemiprime.lean) always has the full periods. For a repeated prime $p=q$ use the full cutoff at width $q^2$. The full cutoff works at every prime power.

Here is the decision when (S) holds and either $2Q\le p$ or $p+1\le q^2$. Let $b=v_q(L(Q))$ and compare at the two heights $q^b p,q^b p^2$.

* If the full value occurs at $q^b p^2$ but the plane bound $Q(p+1)$ fails at $q^b p$, then [the plane cutoff suffices](../../proofs/Orbit/TorusFiveArborOrbitRayCutLower.lean).
* In all other cases [the full cutoff suffices](../../proofs/Orbit/TorusFiveArborOrbitRayCutUpper.lean). When $q^b p^2$ fails, the full cutoff requires at least one additional $q$-digit and $p+1\le q^2$ allows the ordinary construction for the middle layer.

For odd primes $q<p$, the choice can be simplified further.

* If $\tau(qp,q^2p^2)=2qp$, then $q(p+1)$ suffices. This always includes $p\ge2q$.
* Otherwise $2qp$ suffices.

The proof of [this selector](../../proofs/Orbit/TorusFiveArborOrbitRayCutSelector.lean) uses the [two-plane pair estimate](orbit-ray-law.md). It gives $\tau(qp,qp)<q(p+1)$ because $q^2<(q-1)(p+1)$. On the other hand $\tau(qp,qp^2)\ge p(q+1)$. Hence the plane cutoff forces $p^2$, and the failure at $qp$ [forces $q^2$](../../proofs/Orbit/TorusFiveArborOrbitRayCutSquare.lean) too. That is sufficient to preserve the full cutoff whenever the full value occurs at $q^2p^2$.

See also [how the prime exponents follow](orbit-ray-index.md). The [targeted axiom audit](../../checks/targeted/orbit-ray-cut-axioms.txt) covers 44 named theorems across thirteen incrementally compiled Lean modules. It reports only standard Lean axioms.
