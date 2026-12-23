# Solving the final digit with one unknown per bundle

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> This note studies a route through width 243. For the direct criterion at width 729, see [Choosing the last digit](ternary-extension.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

## Consequence at width 729

Consider a feasible graph on $729$ by $3^{14}$, with points $(x,3z(x))$. For each $i<243$ take two of $z(i),z(i+243),z(i+486)$ agreeing through ten ternary digits, if possible. Write $w_i$ for the repeated residue modulo $3^{10}$. **No group needs to agree through eleven digits**, even on an active line.

The [active-line test](active-majorities.md) can still be used when the higher votes are available. Without them, use its external pair, bundle size and direction tests, then solve the system below over $\mathbb F_3$. There is one unknown for each bundle, a collection of indices with the same $i\bmod 81$ and the same $w_i$. Every equation involves at most three unknowns. Some require equality, others require inequality.

This is [necessary and sufficient](../../proofs/Lifts/TorusFiveArborMeanPeriod.lean) for a reusable graph of width 243 at exponent 12 preserving the ten selected digits. A positive answer gives $L(729)=3^{14}=4\,782\,969$ and $h_{5t+r}\le 12t+h_r$ for $t\ge0,r\ge1$. Finding a suitable input or ruling out the smaller period remains open. Failure with one list of ten-digit residues leaves other lists and other constructions to consider.

## The exact rule at powers of three

Work with projected width $p^{a+1}$ and target exponent $a+1+(d+1)$ for $p=3$, $d>0$. We are given compatible outputs $w_i$ through $a+d$ digits, and we seek $v_i$ preserving those digits. Indices run from 0 to $p^{a+1}-1$. The points $(i,pv_i)$ must form a cap with
$$v_p(v_j-v_i)\le v_p(j-i)+d\quad(i\ne j).$$

Use the following preliminary tests.

* At height exponent $a+1+d$, every collinear triple of $(i,pw_i)$ must have $p^{e+d}\mid w_j-w_i$ for each of its pairs, where $e=v_p(j-i)$. This [permanent obstruction test](../../proofs/Lifts/TorusFiveArborMeanBase.lean) is automatic with strict majorities at the baseline from a larger feasible graph. For this application the original width may be $p^{a+1+k}$ for any $k$ at any height exponent. It also suffices to have actual representatives whose counts for every two groups sum to more than $p^k$ at the baseline.
* For every $i,j$ different modulo $p^a$, require $p^{e+d+1}\nmid w_j-w_i$.
* A bundle $B_i$ consists of indices agreeing with $i$ modulo $p^a$ and with $w_i$ modulo $p^{a+d}$ in output. It has at most two members. At a bundle of two, require at most one external direction $S\bmod p$. Such directions come from the lines
  $$w_i-p^d S i=C\bmod p^{a+d}$$
  meeting the bundle and a different input class modulo $p^a$.

The unknown $F(B_i)$ is the arithmetic mean in $\mathbb F_3$ of the last digits of the sought outputs $v_j$ in $B_i$. An arithmetic mean in a field means the sum divided by the size of the set. Each size here is one or two.

For each choice of slope $S$ in the displayed congruence and each ordered triple $x,y,o$ on that lower line in three different classes modulo $p^a$, choose the order so $e=v_p(y-x)\le v_p(o-x)$. Slopes modulo $p^a$ suffice for the congruence. Write $X_i$ for digit $e$ of $i$, and put
$$
c_x=X_o-X_y,\qquad c_y=X_x-X_o,\qquad c_o=X_y-X_x.
$$
Write $[t]_j=\lfloor t/p^j\rfloor\bmod p$. Define the known offset
$$
b_i(S)=\frac{1}{|B_i|}\sum_{u\in B_i}
\big([w_u-p^dSu]_{a+d}-[w_u]_{a+d}\big).
$$
It is independent of the chosen lifts of the earlier outputs. For each of the three indices use weight $m_i=|B_i|$ if $c_i\ne0$, or $m_i=1$ otherwise. Form
$$
M=m_x+m_y+m_o,\qquad
D=\sum_{i\in\{x,y,o\}}c_i(b_i(S)+F(B_i)).
$$
The [entire rule for the triple](../../proofs/Lifts/TorusFiveArborMeanSystem.lean) is

| $M$ | Required condition |
|---:|---|
| 3 | $D\ne0$ |
| 4 | $D=0$ |
| 5 or 6 | Impossible |

The **same** unknown is used on every line through a bundle. In particular any collection of rows of size four gives simultaneous linear equations. There may still be a difficult search for a point obeying every inequality.

## Recovering the points

Use $r_B=2$ if the bundle sees external direction 1, and $r_B=1$ otherwise. The last output digit at $i$ can be chosen as
$$
F(B_i)+r_{B_i}\left([i]_a-\frac1{|B_i|}\sum_{j\in B_i}[j]_a\right).
$$
This has the specified mean. In a pair the internal slope is nonzero and differs from the only possible external direction. Thus the two heights are distinct and a line containing both cannot meet a different bundle. See [the choice of slope](../../proofs/Lifts/TorusFiveArborMeanSpeed.lean) and [the construction](../../proofs/Lifts/TorusFiveArborMeanBuild.lean).

To see why the rule handles three different bundles, fix a lower slope $S$. At each bundle project the lifted points onto $[v_i-p^d S i]_{a+d}$ and multiply by the corresponding coefficient $c_i$. A zero coefficient gives the singleton $\{0\}$. Otherwise the projection is injective by the internal slope test. Its mean is $c_i(b_i(S)+F(B_i))$. The sets have sizes $m_i$. See [the coordinate change](../../proofs/Lifts/TorusFiveArborMeanDigit.lean) and [average calculation](../../proofs/Lifts/TorusFiveArborMeanAverage.lean).

A zero sum of one element from each set means that the three projected digits are affine in $X_i$. Since $X_x\ne X_y$, the affine slope $R$ exists and the line lifts with slope $S+p^{a-e}R$. Conversely any lifted line of this kind gives a zero sum. Changing representatives inside a bundle leaves the three coefficients unchanged. These facts are checked for [individual triples](../../proofs/Lifts/TorusFiveArborMeanRow.lean) and [entire bundles](../../proofs/Lifts/TorusFiveArborMeanGroups.lean). The first preliminary test ensures that every possible new line has the required form. The full equivalence is [Mean.exact_repair](../../proofs/Lifts/TorusFiveArborMeanPeriod.lean).

## A mean identity at every odd prime

Here is the arithmetic behind equality at four. Let $A_1,\ldots,A_s$ be nonempty sets in $\mathbb F_p$ with $p$ odd, and suppose
$$\sum_j(|A_j|-1)=p-2.$$
If $q$ is missing from the set of all sums $a_1+\cdots+a_s$, $a_j\in A_j$, then
$$
\boxed{q=\sum_j\frac{\sum_{a\in A_j}a}{|A_j|}.}
$$
This [identity](../../proofs/Lifts/TorusFiveArborMeanLaw.lean) determines the only possibly missing sum. For the interpolation method see [Karasev and Petrov, Theorem 4](https://arxiv.org/pdf/1005.1177#page=4). We prove the identity directly by divided differences in Lean.

For a set $A$ of size $r+1$ take a linear functional supported on $A$ whose moments $L(x^j)$ vanish below $r$, with moments $1,\sum_{a\in A}a$ at $r,r+1$. Start with evaluation at one point. Adding a point $u$ replaces $L(f)$ by $L((f(x)-f(u))/(x-u))$. The recursion for powers gives the claimed moments. See [interpolation](../../proofs/Lifts/TorusFiveArborMeanForm.lean).

Combine two functionals by applying them in succession to $f(x+y)$. Their first nonzero orders add. At total order $r+s<p$ the leading coefficient is multiplied by $\binom{r+s}{r}$, a unit. The next moment divided by the leading moment and by $r+s+1$ is the sum of the two means when $r+s+1<p$. See [convolution](../../proofs/Lifts/TorusFiveArborMeanConvolve.lean) and [the two moment calculations](../../proofs/Lifts/TorusFiveArborMeanMoments.lean). Append the singleton $\{-q\}$, so zero is missing. Fermat's theorem makes the moment at $p-1$ equal to the moment at zero, which vanishes. The leading order is $p-2$, proving the formula.

For three sets, Cauchy–Davenport forbids a missing sum when their sizes total more than $p+1$. At $p=3$ a total of four means two singletons and a pair. The pair's mean is exactly the digit it omits, so the equality is also sufficient. Three singletons need only one inequality. See [the general restrictions](../../proofs/Lifts/TorusFiveArborMeanRules.lean) and [the exact test at three](../../proofs/Lifts/TorusFiveArborMeanThree.lean). The [necessary system](../../proofs/Lifts/TorusFiveArborMeanPeriod.lean) applies at all odd primes. Sufficiency here is proved at three.

## An example with a genuinely active line

The following outputs give a [checked feasible graph](../../proofs/Lifts/TorusFiveArborMeanTrial.lean) on $27$ by $3^{11}$. Use $i+9t$ as the input.

| $t$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 729 | 1458 | 6561 | 0 | 237 | 9 | 384 | 117 | 723 |
| 1 | 2187 | 5103 | 10206 | 2187 | 2424 | 2196 | 2571 | 2304 | 2910 |
| 2 | 0 | 7290 | 1458 | 729 | 966 | 738 | 1113 | 846 | 1452 |

Use $a=1,d=6$. The repeated outputs modulo $3^7$ are $0,729,1458,0,237,9,384,117,723$. The indices $0,1,2,3$ lie on a common lower line of slope 1. Its bundles are $\{0,3\},\{1\},\{2\}$. No group has a majority at eight digits. The [earlier automatic and active-line tests both fail](../../proofs/Lifts/TorusFiveArborMeanStrict.lean).

A [checked solution](../../proofs/Lifts/TorusFiveArborMeanWitness.lean) has outputs $0,2916,1458,4374,237,9,384,117,723$. It gives a reusable graph of width 9 at exponent 9. This illustrates the improvement in the test. The known least period at width 9 is smaller.

All [99 named results](../../proofs/Lifts/TorusFiveArborMeanReview.lean) passed targeted Lean checks and reported only standard axioms.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
