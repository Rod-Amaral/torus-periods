# Tests for the individual period exponents

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This note continues [the arithmetic cutoff rule](orbit-ray-cut.md). The formulas below replace an array of tests by a few individual torus maxima. Computing the remaining maxima may still require substantial work. No priority claim is intended.

## The two exponents

Let $q,p$ be distinct primes with $p$ odd, $Q=q^a$ for $a\ge1$, $m=Qp$, $b=v_q(L(Q))$ and $t=p+1$. The [first equivalence](../../proofs/Orbit/TorusFiveArborOrbitRayCutIndex.lean) holds without any size restriction on either prime.

$$
\boxed{v_q(L(m))\le k
\quad\Longleftrightarrow\quad
\tau(m,q^k p)=Qt\quad\text{and}\quad
\tau(m,q^k p^2)=2m.}
$$

For the second, assume every nonfull value of $\tau(Q,n)$ is at most $p$. This holds in particular when $p\ge2Q$ or when $Q=q<p$. Then

$$
\boxed{v_p(L(m))\le j\quad\Longleftrightarrow\quad
\tau(m,q^b p^j)=2m.}
$$

Thus any proposed positive period $T$ requires [just three tests](../../proofs/Orbit/TorusFiveArborOrbitRayCutThree.lean) with $k=v_q(T)$ and $j=v_p(T)$, given the primary exponent $b$. These tests use equality to explicit arithmetic bounds. In the first equivalence, the cases are the two nontrivial heights of the prime $p$ in the earlier amplification criterion. Related reductions appear in the earlier [block window](../../proofs/Factors/TorusFiveBlockWindow.lean).

A convenient general lemma is that $v_q(L(m))\le k$ if and only if every height $n$ with $v_q(n)\ge k$ is saturated in the sense of [the one-bit result](orbit-ray-signal.md). For the converse replace just the $q$-part of the least period by $q^k$. All supported unsaturated heights still obey the strict valuation bounds required for periodicity. This gives a direct proof even though the hypothesis permits equality at a different prime for each height.

For the first test, success at $q^k p^2$ implies $\tau(Q,q^k)=2Q$ by projection. For $n$ with $v_q(n)\ge k$, there are three possible complementary maxima at width $p$. When the value is $2$, the ordinary product construction works. When it is $p+1$ or $2p$, one of the tested heights divides $n$. Either way [the projection bound is attained](../../proofs/Orbit/TorusFiveArborOrbitRayCutResolve.lean). For the second test, the construction works whenever $\tau(Q,n)\le p$. Otherwise fullness at width $Q$ forces $q^b\mid n$ and the single tested height suffices.

## A decision at the larger prime

Under the second hypothesis, if $2Q\le p^2$, the [exact exponent](../../proofs/Orbit/TorusFiveArborOrbitRayCutValue.lean) is

$$
v_p(L(Qp))=2+\mathbf1_{\{\tau(Qp,q^bp^2)<2Qp\}}.
$$

This follows since one extra digit supplies capacity for $p^2$ labels. The statement includes every pair $q<p$ when $a=1$. At $p\ge2Q$, the full configuration at $q^bp^2$ exists by the ordinary product construction. The least $q$-exponent then equals the first $k\ge b$ for which the plane test succeeds.

## Odd semiprimes

If $2<q<p$ and the square height $q^2p^2$ is full, [the period is $q^k p^2$](../../proofs/Orbit/TorusFiveArborOrbitRayCutDecompose.lean), where $k$ is the least nonnegative integer for which $\tau(qp,q^k p)=q(p+1)$. The two-plane bound gives $k\ge2$ automatically.

For $5\le q<p$ and $p+1\le q^2$ this gives [a decision with at most two comparisons](../../proofs/Orbit/TorusFiveArborOrbitRayCutComparisons.lean).

| Test | Exact least period |
| --- | --- |
| $\tau(qp,q^2p^2)<2qp$ | $(qp)^3$ |
| Square height full and $\tau(qp,q^2p)=q(p+1)$ | $(qp)^2$ |
| Square height full and $\tau(qp,q^2p)<q(p+1)$ | $q^3p^2$ |

If the square height fails, $p<2q$ and therefore $2p\le q^2$ for $q\ge5$. One extra digit now suffices for both primary amplifications. If the square is full, $q^3p$ supports the plane bound by the label construction. Several earlier results such as [the large-prime rule](../../proofs/Factors/TorusFiveOrbitAll.lean) resolve these tests by arithmetic alone in broad ranges. The table applies also without those large-prime assumptions.

The [targeted axiom audit](../../checks/targeted/orbit-ray-index-axioms.txt) covers 24 named theorems across seven incrementally compiled Lean modules. It reports only standard Lean axioms.
