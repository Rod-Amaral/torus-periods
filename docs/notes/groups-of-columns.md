# A bound using groups of columns

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $N=2^A$, $A\ge2$, and let $p$ be a prime satisfying $20(A-1)+12<p<2N$. With the same definitions as in the [width 496 proof](width-496.md), the [new obstruction](../../proofs/Factors/TorusFiveRegionBound.lean) gives
$$
\tau(Np,N^2p^2/2)<2Np,\qquad v_p(L(Np))\ge3.
$$
If in addition $2N\le p^2$ then
$$
\boxed{L(Np)=2^{2A-2+\lceil\log_2(p+1)\rceil}p^3.}
$$
This extends the range for large $N$. The independent width 496 argument covers some smaller cases outside this range. For example $A=13,p=257$ gives $N=8192$ and $L(2{,}105{,}344)=145{,}810{,}643{,}595{,}821{,}056$. See [the formula and example](../../proofs/Factors/TorusFiveRegionPeriod.lean).

## Simultaneous projections

The main change is to study an entire group of columns that carry identical quadratic functions. As before, assume a full set, fix $z$ and choose one occupied column $b$. Choose the smallest $l\in[0,A]$ such that all columns $x\equiv b\bmod 2^l$ are occupied and have the same high-digit quadratic as $b$. This group contains $M=2^{A-l}$ columns. Existence follows by starting with the singleton. The smaller $l$ is, the larger the group.

Use the [low digit argument](../../proofs/Factors/TorusFivePairedRigid.lean) through the first $l$ digits of $y_b$. At each split, one side has at most two sections. Otherwise the proof would supply a larger group carrying the same quadratic, contradicting the choice of $l$. Thus after $l$ steps we keep at least $p-2l$ sections with these digits fixed.

For levels $k=1,\ldots,A-1$ consider a short direction with intercept $y-2^k u x$ modulo $2^{A+k}$, as in the width 496 proof. At the start of level $k$ the surviving sections agree on the first $l+k-1$ height digits at column $b$. Within each section, if a group column differs from $b$ by an amount of exact order $j$, the height difference is divisible by $2^{j+k}$. At $k=1$ the second assertion is the long-line congruence. It ensures all group columns share the next height bit at a given section. Split the sections on this bit.

### Why three sections force a bijection

On a side with $s\ge3$ sections let $v$ be the common height modulo $2^{l+k}$. Every point in these sections and columns has intercept congruent to $v-2^k u b$ modulo $2^{l+k}$. This leaves exactly $M$ possible lines. Each receives at most $s$ points. Indeed if it receives two from the same section they have the same full coordinates on the prime component, so a third is forbidden. Otherwise there is at most one hit per section. The $Ms$ points must therefore use every one of the $M$ lines exactly once per section. See [the counting lemma](../../proofs/Factors/TorusFiveRegionCount.lean) and [the projection theorem](../../proofs/Factors/TorusFiveRegionFill.lean).

Before level $k$ there are at least $p-2(l+k-1)$ sections left. Since $l\le A$ and $k\le A-1$, the larger side has size $s$ with $5s>2p+6$. Each of its $M$ lines now has a full track of $z$ with the group's quadratic. Indeed the [overlap bound](../../proofs/Factors/TorusFiveRegionArc.lean) rules out a line with constant $z$, and three agreements identify the track. Consequently in **every** section each of these lines must have a point of $z$ with the group's high digit.

### Why the other side has size at most two

Suppose the smaller side has at least three sections. Choose $u=1$ and fix a section $r$ on that side. The $M$ points just required all come from outside the group, since the two possible intercept classes differ at bit $l+k-1$. Thus $l>0$. Each of these points must come from the neighboring group of columns congruent to $b$ modulo $2^{l-1}$ but different modulo $2^l$.

Indeed suppose a supplying point has column difference of exact order $j<l-1$. Changing $u$ by $2^{l-1-j}$ changes the relevant intercept class by exactly the bit $l+k-1$. The slope remains admissible. In this direction the supplying point lies on one of the smaller side's $M$ lines. That line already has a point in the group at section $r$, with exactly the same prime coordinates, and also a point from another section of the smaller side. This contradicts the cap condition. See [the exclusion](../../proofs/Factors/TorusFiveRegionSupply.lean) and [slope change](../../proofs/Factors/TorusFiveRegionChange.lean).

The neighboring group has exactly $M$ places. The required points are distinct and use different columns, so they fill the group. In every section of the smaller side each of the neighboring columns therefore agrees in high digit with the original group. Three agreements force the same polynomial. This contradicts maximality. See [the bijection](../../proofs/Factors/TorusFiveRegionComplete.lean) and [merging argument](../../proofs/Factors/TorusFiveRegionMerge.lean).

Thus at most two sections are lost. For the surviving sections, no other point of $z$ can share any line of this level through the point in column $b$, since each is a full track. The height divisibility used in the induction gains one power of two, since a difference of exact order $j+k$ would put the pair together in an admissible direction. See [alignment](../../proofs/Factors/TorusFiveRegionAlign.lean), [separation](../../proofs/Factors/TorusFiveRegionAlone.lean) and [iteration](../../proofs/Factors/TorusFiveRegionChain.lean).

At least one section survives all levels. In that section any other point of $z$ would share one of the forbidden short lines with the point in column $b$. Hence there is at most one point of $z$ in every section, since the number of columns is fixed. This forces $2N\le p$, a contradiction. The conversion to the least period uses the same [finite test and growth bounds](blocks.md) as the width 496 proof.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
