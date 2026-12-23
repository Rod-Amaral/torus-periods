# Three odd primes and two candidate heights

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the largest number of distinct points with no three on the image of an integer line on the $m$ by $n$ torus. Two points per column is the upper bound. Let $F(m)$ be the first positive height at which $\tau(m,n)=2m$, and let $L(m)$ be the least period of the whole sequence starting at height one. Write $v_p$ for the exponent of $p$ in an integer.

Suppose $c<q<p$ are odd primes, $q\ge43$, $4c^2\le q$ and $p\ge T(2c)$ with $T$ as in [the parabola argument](parabola-reflections.md). Put $m=cqp$ and $R=c^{\lceil\log_c p\rceil}$. The hypotheses are sufficient and the bound on $p$ is very large.

| Range | First full height $F(m)$ |
| --- | --- |
| $p\ge2cq$ | $m^2$ |
| $p<2cq$ and either $p<2q$ or $R\ge cq$ | $qm^2$ |
| $2q\le p$ and $R<cq$ | Either $qm^2$ or $cR(qp)^2$ |

See [odd_triple](../../proofs/Growth/TorusFiveSpinRange.lean) for the exact cases and [odd_choice](../../proofs/Growth/TorusFiveSpinChoice.lean) for the two candidates. In the last row the smaller candidate suffices exactly when the maximum is reached at that height. Which candidate wins in this range is open here. These are first heights. For the least period the [two largest prime exponents](colored-secants.md) are known in the lower two ranges, while the power of $c$ still needs to be determined.

## A stronger restriction on repeated labels

The [earlier result](parabola-reflections.md) concerns full caps with width $acp$ and height $bc^kp^2$ for a rigid rectangle $(a,b)$ and pairwise coprime components $ab,c^{k+1},p$. A track keeps the column modulo $ac$ and the label (height modulo $p$) fixed, while the column modulo $p$ runs through the field. If two tracks repeat a label, their parabolas of second height digits at $p$ coincide, and the $c$-component heights along either track are all distinct. Previously this gave $c^k\ge p$.

We show that for odd $c$ a repeated label forces $c^k\ge cp$. Suppose otherwise. The case $k=0$ is immediate. For $k>0$, any one residue class modulo $c$ has only $c^{k-1}<p$ lifts. Thus the low height digit modulo $c$ varies along the track.

1. Restrict to one column modulo $a$ and remove that component. We have a full cap of width $cp$ and height $c^kp^2$. The [two-prime count](../../proofs/Factors/TorusFiveSplitCount.lean) says that through each point, at its fixed height modulo $cp$, the occupied columns extend in a complete line along the $c$ or the $p$ direction. The $p$ direction would give the same low digit everywhere on the track, by uniqueness. Therefore [all $c$ columns carry the label](../../proofs/Growth/TorusFiveSpinSpread.lean).
2. The [parabola argument](../../proofs/Growth/TorusFiveSpinArray.lean) applies again in this smaller rectangle. The $c$ tracks agree in both $p$-height digits at each parameter. Choose any two different parameters. The $2c$ corresponding points project to just two $p$-component locations. Any triple is collinear there, so they [form a full cap on the $c$ component](../../proofs/Growth/TorusFiveSpinTwo.lean).
3. Since $p>c^{k-1}$, choose the two parameters so that at one column the heights agree modulo $c^{k-1}$. The vertical pair forces every other point to have that same residue, by [the digit condition](../../proofs/Growth/TorusFiveSpinDigit.lean). Dividing out the common digits leaves $2c$ points in a $c$ by $c$ plane. The maximum there is $c+1<2c$, [a contradiction](../../proofs/Growth/TorusFiveSpinVertical.lean).

In Lean, [low_stable](../../proofs/Growth/TorusFiveSpinStable.lean) first gives constancy of the low digit, then [odd_required](../../proofs/Growth/TorusFiveSpinOdd.lean) applies the pigeonhole argument.

## Why only two candidates survive

The first height at width $c$ is $c^2$. The [spacing construction](spaced-primes.md) gives the top row of the table. In the other rows, $2cp\le q^2$ by the hypotheses. Adding $p$ and then $q$ by the Henriksson construction gives the upper bound $qm^2$.

Write any full height as $d(qp)^2$. We have $c^2\mid d$. If it lies below $qm^2$ then $d<c^2q$, so neither $q$ nor $p$ divides $d$. Removing the other factors leaves a full cap at height $c^{v_c(d)}(qp)^2$, and the $qp$ slice gives $2q\le p$. Since $p<2cq$, some label repeats. The new restriction now requires $c^{v_c(d)}\ge cp$, hence at least $cR$. The next power $c^2R$ exceeds $c^2q$. This [forces exactly $cR$](../../proofs/Growth/TorusFiveSpinSmall.lean) and gives the table.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
