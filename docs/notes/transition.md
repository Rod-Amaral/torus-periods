# The first change of odd exponent at binary widths times a prime

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $\tau(m,n)$ be the largest size of a set of distinct points with no three on the image of one integer line on the $m$-by-$n$ torus. Let $L(m)$ be its least positive period in the height starting at one. Take a prime $p\ge19$, $A\ge1$ and $N=2^A$. The following formula holds **through the entire range $2N\le p^2$**.

$$
\boxed{L(Np)=2^{2A-2+\lceil\log_2(p+1)\rceil}
\begin{cases}
p^2 & 2N<p,\\
p^3 & p<2N\le p^2 .
\end{cases}}
$$

Equality $p=2N$ is impossible. The [Lean proof](../../proofs/Factors/TorusFiveResetPeriod.lean) also gives the equivalence for all positive shifts of the true maximum. Here are two examples of the second case.

| Width | Factors | Least period |
| --- | --- | --- |
| 496 | $16\cdot31$ | $61{,}011{,}968$ |
| 2,432 | $128\cdot19$ | $899{,}022{,}848$ |

More generally for **every** $p<2N$ in this family, even when $p^2<2N$,
$$
\tau(Np,N^2p^2/2)<2Np,\qquad v_p(L(Np))\ge3.
$$
The power of two is exact without the size restriction, by [the separate binary calculation](binary-prime.md). The odd part beyond the displayed range remains open.

The first branch of the formula was already proved in [v1.4.0](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusFiveRepeatRange.lean). The finite period method and labeled product construction are due to [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). The [transfer calculation](blocks.md) gives the upper exponent three in the second branch. It also explains why excluding a full configuration at height $N^2p^2/2$ suffices for the lower bound. Full size at that height is the issue in the proof below.

## The main idea

The [group argument](groups-of-columns.md) loses at most two sections at every digit. We now recover them by changing coordinates at each level. The key is that lines already proved to have full tracks can be used in place of the long lines in the interpolation argument.

Assume there is a full configuration of $2Np$ points and use the notation of the [width 496 proof](width-496.md). Fix a residue $z$ on the prime component. Its occupied binary columns are independent of the section $r$. Each such column $x$ has height $y_x(r)$ on the binary rectangle and a quadratic function $h_x(r)$ giving the high digit on the prime component.

A short direction of level $j$ has intercept $y-2^j u x$ modulo $2^{A+j}$, for odd $u$ if $j<A-1$ and arbitrary $u$ at the final level. We call a line full for $z$ if it carries exactly one point of $z$ at every $r$. The [pairing result](paired-lines.md) gives this precisely when the line has a point of $z$ and also a point of another residue.

## 1. Change coordinates at each level

Suppose that every line through a point of $z$ in the first $k$ levels is full for $z$, with $0\le k<A-1$. At the start $k=0$ this is vacuous. Two occupied columns of $z$ agreeing modulo $2^j$ have heights in the same section agreeing modulo $2^{j+k+1}$. Otherwise the pair would lie on a long line or a short line of level at most $k$. The precise proof uses the [alignment step](../../proofs/Factors/TorusFiveRegionAlone.lean).

Every line through a point of $z$ of the form
$$
2^k x-2^d y=c\bmod 2^{A+k},\qquad d\ge0,
$$
carries a full track. For $d\ge k$ cancel $2^k$ to get a long line. For $d<k$ cancel $2^d$ to get a line of level $k-d$. See [the projection lemma](../../proofs/Factors/TorusFiveResetStage.lean). In particular $y$ modulo $2^k$ is fixed across all points of $z$.

The following rule now takes the place of the original switch. Start from the point of column $b$ in section $t$ and follow the track to section $r$. For $m\le j+k$, $j<A$, take $d=j+k-m$. If $y_b(t)$ and $y_b(r)$ agree modulo $2^m$, the selected column agrees with $b$ modulo $2^j$. The next column bit agrees exactly when the next height bit agrees. This follows by successively lifting the congruence using the extra $k+1$ digits of agreement within a section. See [the test and switch](../../proofs/Factors/TorusFiveResetSwitch.lean).

## 2. At most two exceptions in total

Fix one column $b$ and let $l$ be minimal such that all columns congruent to it modulo $2^l$ are occupied and have the same polynomial $h_b$. Call this group $U$. The following stronger agreement holds at every stage.
$$
\text{At least }p-2\text{ sections have the same }y_b(r)\pmod{2^{l+k}}.
$$

For $l=0$ this follows from the preceding projection lemma. For $l>0$, start at precision $k$ and advance one bit at a time. Suppose at least $p-2$ sections agreed at the preceding precision. At least three agree on the new bit too. Fix their common prefix and consider **any** section $t$ disagreeing with it, including earlier exceptions. Its first differing bit $m$ has $m\le l-1+k$.

The switch with $j=l-1$ forces an occupied column in the neighboring group of columns that agree with $b$ modulo $2^{l-1}$ but disagree modulo $2^l$. Successively switching at higher $j$ gives every column in that group. The same first differing bit is shared throughout both groups because of height agreement within sections. Now start on each neighboring column at $t$ and apply the switch back towards the three agreeing sections. In each of them the track lands in $U$. By quadratic interpolation its high digit at $t$ is $h_b(t)$. See [existence](../../proofs/Factors/TorusFiveResetPresent.lean) and [reflection](../../proofs/Factors/TorusFiveResetReflect.lean).

Three exceptional sections would therefore give the identical polynomial $h_b$ throughout the neighboring group, contradicting minimality of $l$. Thus after each bit there are at most two exceptions **among all sections**. This is the [recovery lemma](../../proofs/Factors/TorusFiveResetRestore.lean).

## 3. Cover every occupied line

For the next level $k+1$, split the recovered sections according to the next height bit. The larger side has size at least $(p-1)/2$, hence $5s>2p+6$ for its size $s$ because $p\ge19$. Apply the [three-section counting and merging argument](groups-of-columns.md). The smaller side has at most two sections. The surviving side has more than half of all sections. On this side the $M=2^{A-l}$ columns of $U$ occupy each of the $M$ lines compatible with the new prefix exactly once, in each surviving section. All those lines are full tracks of $z$. See [the renewed estimate](../../proofs/Factors/TorusFiveResetRenew.lean).

We must ensure that these full lines account for all points, even though different groups may have different surviving sections. Fix the new direction. Two disjoint groups have disjoint families of full lines, since some section belongs to both surviving sets, and a full line contains just one point of $z$ there. Groups defined by binary congruences are nested or disjoint. Choose one of largest size, remove its columns and repeat on the remaining columns. These groups cover all occupied columns and their line families are disjoint. Each family supplies as many lines as the size of its group. Every one of these lines contributes a point of $z$ in every section. This accounts for every point of $z$ in every section and proves the induction step. See [the packing lemma](../../proofs/Factors/TorusFiveResetPack.lean), [the count in one group](../../proofs/Factors/TorusFiveResetParcel.lean) and [the covering proof](../../proofs/Factors/TorusFiveResetAll.lean).

After the last level, two points of the same $z$ in one section would have to share a short line, which is impossible. A section has $2N$ points and just $p$ possible residues, so [the final obstruction](../../proofs/Factors/TorusFiveResetBound.lean) is $2N\le p$. This proves the claimed strict bound when $p<2N$. The Lean parameter $a$ equals $A-1$.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
