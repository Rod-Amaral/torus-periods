# The first full height and the least period typically have different sizes

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $F(m)$ be the smallest positive height at which $2m$ distinct points can be placed on the width-$m$ torus with no three on the image of one integer line. Let $L(m)$ be the least period of the sequence of maxima in height. Take $m>1$. Write $F(1)=1$ solely as a bookkeeping convention in products.

## Results

For every fixed integer $k\ge1$,
$$
\boxed{\lim_{N\to\infty}\frac1N\#\{2\le m\le N:L(m)\le F(m)^k\}=0.}
$$
In other words, the least period eventually exceeds any fixed power of the first full height outside a set of natural density zero for that power. This is [the Lean separation theorem](../../proofs/Factors/TorusFiveFirstGap.lean). It quantifies over all periods and states the limit using integer tolerances. The finite estimate is weak for ordinary numerical sizes.

In addition, $F(m)$ divides every period and
$$
\boxed{\prod_{m=1}^N F(m)\le (N!)^6.}
$$
See [the minimality, divisibility and product proofs](../../proofs/Factors/TorusFiveFirstLeast.lean). In particular when $D\ge2$ and $N\ge D^2$, at most $2N/D$ widths up to $N$ have $F(m)>m^{12D}$. This estimate and the [uniform bound for every width](full-heights.md) give different types of information.

## Why the first height divides the period

For any period $P$, the [reduction to a greatest common divisor](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusLeast.lean) says that the maximum at $F(m)$ is the same at $\gcd(F(m),P)$. The latter is a positive integer no larger than $F(m)$, so minimality forces equality.

## Charge each prime only for the factors already used

Write $S_p(m)=\prod_{q\le p}q^{v_q(m)}$ over primes $q$. Add the maximal prime powers in $m$ in increasing order of their primes. The labeled product construction comes from [Henriksson, Lemma 3 and Theorem 4](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). At the step from $r$ to $rp^a=S_p(m)$, the height can be multiplied by
$$p^{\lceil\log_p(2r)\rceil+\operatorname{cost}(p,a)}
\le (rp^a)(p^a)^2,$$
where the cost is $2a-2$ at two and $3a-2$ otherwise. This uses the [explicit threshold bound](../../proofs/Factors/TorusFiveScaleUpper.lean). All the height factors used earlier are coprime to $p$. Thus the [ordered construction](../../proofs/Factors/TorusFiveFirstStep.lean) proves
$$
F(m)\le m^2\prod_{p\mid m}S_p(m).
$$
The order matters. Each occurrence of a small prime contributes to several factors in this product, while the largest prime contributes only once. The classical probabilistic study of ordered prime factors gives useful context, for example [work on Billingsley's theorem](https://tenenb.perso.math.cnrs.fr/PPP/Billingsley.pdf). We use elementary finite products below.

## A factorial estimate

For a fixed prime $p$, put $U=\lfloor N/p\rfloor$. On multiplying over the multiples of $p$ and using multiplicativity,
$$
\prod_{\substack{m\le N\\p\mid m}} S_p(m)=p^U S_p(U!).
$$
For each prime $q\le p$ put $d=\lfloor p/q\rfloor\ge1$. Since $p\le dq+q-1\le 3d(q-1)$ and $(q-1)v_q(U!)\le U$ by Legendre's formula,
$$
p v_q(U!)\le 3dU.
$$
Hence $S_p(U!)^p\le(\prod_{q\le p}q^{\lfloor p/q\rfloor})^{3U}\le(p!)^{3U}\le p^{3pU}$. This is [the factorial bound](../../proofs/Factors/TorusFiveFirstFact.lean). Taking the product over $p\le N$ gives
$$
\prod_{m\le N}\prod_{p\mid m}S_p(m)
\le \prod_{p\le N}p^{4\lfloor N/p\rfloor}\le(N!)^4.
$$
The factor $m^2$ in the ordered construction supplies the other two powers of $N!$. See [the double product](../../proofs/Factors/TorusFiveFirstMean.lean).

## Counting exceptional widths

For $N\ge D^2$ there are at most $N/D$ widths with $m^2<N$. Among the others, each with $F(m)>m^{12D}$ contributes at least $N^{12D}$ to the product of $F(m)^2$, bounded by $N^{12N}$. This proves [the tail bound](../../proofs/Factors/TorusFiveFirstTail.lean).

Finally the [earlier estimate for periods](typical-growth.md) puts at most $4N/D$ widths in $L(m)\le m^{12Dk}$ as soon as $N\ge2^{32^{130(12Dk)D}}$. The two exceptional sets together account for at most $6N/D$ widths. Elsewhere $L(m)>m^{12Dk}\ge F(m)^k$. One may take $D$ arbitrarily large.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
