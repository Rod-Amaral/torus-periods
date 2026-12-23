# An exact period below the threshold for distinct labels

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the maximum size of a set with no collinear triple on the $m$-by-$n$ torus. Here lines are images of integer lattice lines. Let $L(m)$ be the least positive period of this maximum in the height, starting at height one.

## Result

Let $A\ge2$, $N=2^A$, $H=N^2/2$. Suppose $p$ is prime and
$$
p\ge31,\qquad N+2(A-1)<p<2N .
$$
Then
$$
\tau(Np,Hp^2)<2Np,\qquad
\boxed{L(Np)=2^{2A-2+\lceil\log_2(p+1)\rceil}p^3.}
$$

For $N=16,p=31$ this excludes 992 points at width 496 and height 123,008. The least period is **61,011,968**. By comparison, the [earlier result](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/graph-work/linear-range.md) for primes above $2N$ gives the same expression with $p^2$ in place of $p^3$. The [Lean statements](../../proofs/Factors/TorusFivePairedPeriod.lean) include leastness for sets of distinct points and divisibility of every period.

The projection bound and construction used in the finite period method go back to [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). Here is how the geometry decides the remaining factor. The [binary exponent theorem](binary-prime.md) fixes the power of two. Since $2N\le p^2$, the [transfer bounds](blocks.md) leave only $p^2,p^3$ for the odd part. If $p^2$ worked, the [amplification condition](../../proofs/Factors/TorusFiveBlockWindow.lean) at the first full binary height $H$ would give $\tau(Np,Hp^2)=p\tau(N,H)=2Np$. So it suffices to prove the strict inequality.

## 1. Quadratic graphs on lines

Assume a full configuration of $2Np$ points. Use $(x,y)$ for the binary coordinates modulo $N,H$ and $(r,z+ph)$ for the coordinates modulo $p,p^2$, with $0\le z<p$. We use $r,z,h$ as field elements. Recall the [short-line dichotomy](paired-lines.md). A line meeting more than one $z$ has exactly one point of each of its two residues at every $r$. A line with constant $z$ has zero or two points at each $r$ and at most $p+1$ points in all.

A long line $x-ty=c\bmod N$ contains exactly $2p$ points. Indeed each of the $N$ parallel lines contains at most $2p$ by projection to the other component. The same pairing argument then gives the first alternative of the dichotomy on every long line. In particular for each fixed $z$ the occupied columns $x$ are independent of $r$, each with one point for each $r$. Denote its height by $y_x(r)$ and its high digit by $h_x(r)$. If two such columns agree modulo $2^j$ with $0\le j<A$, their heights at the same $r$ agree modulo $2^{j+1}$. Otherwise a linear congruence would put both points on a common long line. See [long lines](../../proofs/Factors/TorusFivePairedVertical.lean), [selection](../../proofs/Factors/TorusFivePairedGraphs.lean) and [congruence](../../proofs/Factors/TorusFivePairedLip.lean).

Any selection of one point of this $z$ at every $r$ on one binary line gives an arc $(r,h(r))$ over the field after subtracting $z$ and dividing the height by $p$. We call the selection a track. The graph of a function on an odd prime field that is an arc is a parabola. The [Lean proof](../../proofs/Factors/TorusFiveParabolaQuadratic.lean) uses Segre's tangent identity. If $t(r)$ is the missing finite slope at $r$, then
$$
2(h(s)-h(r))=(t(r)+t(s))(s-r).
$$
Evaluating at 0 and 1 makes $t$ affine and $h$ quadratic. Thus [three agreements imply equality](../../proofs/Factors/TorusFivePairedCode.lean). This is the interpolation principle used in decoding quadratic evaluation codes.

We need one other estimate. A fixed track can visit a given short line with constant $z$ in at most $(2p+6)/5$ sections. If it visits $m\ge2$ times, the paired points form a $2m$-point arc after division by $p$. It shares exactly $m$ points with the track parabola. The [tangent interpolation bound](../../proofs/Factors/TorusFiveParabolaOverlap.lean) for these arcs is $m\le2(p+2-2m)+2$. See [the double graph estimate](../../proofs/Factors/TorusFiveParabolaPairs.lean) and [the track bound](../../proofs/Factors/TorusFivePairedDense.lean). At $p=31$ the integer bound is 13.

## 2. Low binary digits

Fix a column $x$ of a fixed $z$. Among sections where $y_x(r)$ has a fixed residue modulo $2^l$, $0\le l<A$, consider a split according to its next bit. Suppose each side has at least three sections.

Every column congruent to $x$ modulo $2^l$ is then occupied, and their high digits are **identical quadratic functions** of $r$. To see why, for $l\le j<A$ follow a long line of slope parameter $2^{j-l}$ through a chosen point on one side. The [switch calculation](../../proofs/Factors/TorusFivePairedSwitch.lean) says its selected column agrees with the starting one modulo $2^{j+1}$ on that side and differs by $2^j$ modulo $2^{j+1}$ on the other. The same works from any occupied column in the group because the split bit is shared. Thus every next column bit can be prescribed in turn. Now descend from $j=A-1$ to $l$. High digits already agree within each class modulo $2^{j+1}$. Interpolating the track on three sections of each side proves equality between the two classes. See [existence](../../proofs/Factors/TorusFivePairedFork.lean) and [rigidity](../../proofs/Factors/TorusFivePairedRigid.lean).

There can be at most $N$ sections with the fixed residue modulo $2^l$ in such a split. Otherwise two of them would have $y_x$ equal modulo $2^{A+l}$. Look from the point of column $x$ in the first of those two sections. Every short direction can hit at most one other point of the two groups combined. A triple in these groups repeats one of the two points in the $p$-component, so is collinear there. But each group excluding column $x$ costs at least $(A-l)N/2$ directions, since for each $j=l,\ldots,A-1$ there are $N/2^{j+1}$ columns of difference of exact order $j$ and each costs $2^j$. The second point at $x$ costs at least $lN/2$ more. This exceeds the available $AN/2$. See [the upper count](../../proofs/Factors/TorusFivePairedBudget.lean), [lower count](../../proofs/Factors/TorusFivePairedCost.lean) and [contradiction](../../proofs/Factors/TorusFivePairedSparse.lean).

Starting with $p>N+2(A-1)$, we may therefore keep all but two sections at each of the $A$ steps. The [survivors](../../proofs/Factors/TorusFivePairedNearly.lean) share one residue modulo $N$, and there are more than $H/N$ of them. Two repeat the exact same binary point. Hence two different columns cannot have identical high-digit functions. At the repeated point, taking the other column in one of the two sections would give a forbidden triple. See [the distinctness proof](../../proofs/Factors/TorusFivePairedDistinct.lean).

Call columns differing by $N/2$ twins. At most two sections per pair have equal high digits. In fact every column's low $A$ height bits are fixed outside just these exceptions. For any first deviation at bit $l$, use the switch with $j=A-1$. The track follows the original column on at least three surviving sections and goes to its twin on the deviation. Interpolation therefore forces equal high digits at the deviation. There are at most $N/2$ twin pairs. Choose a [reference section](../../proofs/Factors/TorusFivePairedBad.lean) avoiding all their exceptions for this $z$. This proves [the initial agreement](../../proofs/Factors/TorusFivePairedFlat.lean).

## 3. The remaining digits

Suppose heights agree with the reference modulo $2^{A+k-1}$ outside each column's two possible exceptions, for $1\le k<A$. Consider short lines
$$
y-2^k u x=c\pmod{2^{A+k}},
$$
where $u$ is odd, or arbitrary if $k=A-1$. These give the earlier [short directions](../../proofs/Factors/TorusFivePairedRep.lean). Each column is confined outside its exceptions to one of two parallel lines with the same intercept modulo $2^{A+k-1}$.

No two columns of the reference can share one such line. Otherwise this line has constant $z$. If the other line has no full track of $z$, a single column would need at least $p-2$ visits to the two lines together. If it has a full track, at most one column can use that line per section, so one or both must visit the first line in at least $p-4$ sections. Both cases contradict $2\lfloor(2p+6)/5\rfloor<p-4$ for primes $p\ge31$. See [the covering argument](../../proofs/Factors/TorusFivePairedCover.lean) and [separation](../../proofs/Factors/TorusFivePairedApart.lean).

Every occupied line in the reference therefore has a full track of $z$, by pairing. These lines exhaust the points of $z$ at every section because their number is independent of the section. A column changing lines outside its exceptions would have to move to a line belonging to a reference column with the same coarse intercept. Such columns must be twins. For a difference of exact order $j<A-1$, adding $2^{A-1-j}$ to $u$ aligns their intercepts completely, contradicting separation. For twins at the last level even an odd adjustment is allowed. See [transport](../../proofs/Factors/TorusFivePairedTransport.lean) and [the slope adjustment](../../proofs/Factors/TorusFivePairedTwins.lean).

For twins the tracks on the two lines are forced by interpolation. Each column visits one track at least three times, hence has its quadratic. The reference has distinct high digits, so each quadratic belongs to the track of its own reference point. A switch forces equal high digits and is excluded outside the exceptions. This [advances the agreement](../../proofs/Factors/TorusFivePairedStay.lean) by one bit, through [every level](../../proofs/Factors/TorusFivePairedAdvance.lean).

Finally, two distinct columns of this $z$ in the reference would have first-coordinate difference of some exact order $j<A$ and height difference divisible by $2^{j+1}$. Such a pair lies on [one of the short lines](../../proofs/Factors/TorusFivePairedBeamExists.lean), already excluded. Thus each $z$ occurs at most once in each section $r$. This would require $2N\le p$, [a contradiction](../../proofs/Factors/TorusFivePairedObstruction.lean).

The Lean parameter $a$ is $A-1$. The [main file](../../proofs/Factors/TorusFivePairedPeriod.lean) converts the obstruction to the least period. The simple formula for arbitrary widths remains open.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
