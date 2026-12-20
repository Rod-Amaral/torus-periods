# How different prime powers affect the least period

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

This research note extends [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0). Write $L(m)$ for the least positive period at width $m>1$, starting at height one. No priority claim is made here.

## How large can the interaction be?

For $m=rp^a$ with $p$ prime, $a\ge1$ and $p\nmid r$, put $e=v_p(L(p^a))$. Then

$$
e\le v_p(L(m))\le e+\lceil\log_p(2r)\rceil-1.
$$

In particular, when $p\ge2r$ the exponent at the mixed width is **exactly the one at the prime power**, for every $a$. The exponent is determined even if the primary period is given by a construction unrelated to the digit formulas of v1.2.0.

Put $H(m)=\prod_{p^a\parallel m}L(p^a)$. Each $L(p^a)$ is a power of $p$ since it divides the explicit period. Combining the inequalities gives

$$
H(m) \mid L(m) \mid H(m)\prod_{p^a\parallel m} p^{\lceil\log_p(2m/p^a)\rceil-1}.
$$

The upper bound is sharp even at some mixed widths. Take $m=753=3\cdot251$. The [two-prime theorem](../TorusExact.lean) gives $L(m)=3^7\cdot251^2=137783187$, exactly $3^5$ times $H(m)=567009$. This exhausts the allowance since $243<502<729$. At width $58=2\cdot29$, the ratio $26912/(2\cdot841)=16$ is below the upper allowance of 32. A short evaluation of the ratio in general is still open.

## Why one label digit is free

The amplification criterion in [TorusAmplify.lean](../TorusAmplify.lean) asks whether, for every divisor $s$ of a fixed explicit period of $r$, the maximal size at $(r,s)$ is multiplied by $p^a$ when passing to $(rp^a,sp^b)$. This succeeds exactly when $b\ge v_p(L(rp^a))$. The auxiliary size uses lists and equals two on the one-point torus.

For $r=1$, the only divisor is 1. Thus the exponent $e$ is the first level $b$ where $2p^a$ points fit at $(p^a,p^b)$. At a mixed width one must still achieve that size on the prime-power component, by taking $s=1$ and removing a coprime cyclic factor. This proves the lower bound.

Suppose $2p^a$ points fit at $(p^a,p^b)$, which implies $b\ge a$ by counting rows. By the [row-matching lemma](../TorusTreeSelect.lean), choose one representative $Q_x=(X_x,Y_x)$ above each horizontal residue $x$ so that for $0\le j\le a$,

$$
p^j\mid x-y \ \Longrightarrow\ p^{j+1}\mid Y_x-Y_y.
$$

In particular the lowest vertical digit is common to every representative. Given $k\ge0$, place $p^{k+1}$ labeled copies on the local torus of width $p^a$ and height $p^{b+k}$. Copy $i$ has points

$$
(X_x,\ i+p^kY_x),\qquad 0\le i<p^{k+1}.
$$

Any collinear triple of distinct indices must have **three different labels**. For three equal labels, cancel $p^k$ in the vertical differences. A line gives integer lifts of both difference vectors with determinant zero. After cancellation the lifts still have zero determinant, so they are integer multiples of one primitive vector and would give a forbidden triple of representatives.

If just two labels agree, take the first point of the equal pair as anchor. Write $j<a$ for the horizontal order of the pair. Its vertical difference is divisible by $p^{k+j+1}$. The other vertical difference has order at most $k$ because the labels differ by less than $p^{k+1}$ and all the $Y_x$ agree modulo $p$. This persists for all lifts since $b\ge a$. The two terms in the determinant have different orders and cannot cancel.

The complementary configuration uses at most $2r$ labels. Taking $k=\lceil\log_p(2r)\rceil-1$ gives enough labels. Attach one complementary point to each label, and use the Chinese remainder theorem. The only possible local triples have three different labels, which are ruled out on the complementary torus. This proves the upper bound. See [the two label cases](../TorusTransferRows.lean), [the product construction](../TorusTransferProduct.lean), [the transfer theorem](../TorusTransfer.lean) and [the product bounds](../TorusPeriodBounds.lean).

## A lower bound from any coprime decomposition

For any coprime $u,v>1$,

$$
L(u)L(v)\mid L(uv).
$$

Indeed every period $M$ at $uv$ is already a period at $u$. Let $P$ be the explicit period at $u$. All prime divisors of $P$ divide $u$, so $v$ is coprime to every $d\mid P$. At height $d$ the factor $v$ therefore has no effect on the maximum. Use the gcd reduction at width $uv$ and remove $v$ again at height $\gcd(d,M)$. This gives $\tau(u,d)=\tau(u,\gcd(d,M))$ for every $d\mid P$. Replacing any height $n$ by $\gcd(n,P)$ now shows $M$ is a period at $u$. The same holds for $v$. Their least periods are coprime, proving the assertion. See [TorusCoprimePeriods.lean](../TorusCoprimePeriods.lean).

For example, at width $58\cdot669=38802$ this forces every period to be divisible by $26912\cdot36252441=975625692192$. This conclusion uses the exact formulas at two smaller composite widths and makes no claim that their product itself works at width 38,802.

The text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../LICENSE).
