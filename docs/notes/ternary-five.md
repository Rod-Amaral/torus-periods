# The exact least period at width 243

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

**Result.** The least period of the maximum number of points with no three on a line on a $243$ by $n$ torus, for $n\ge1$, is
$$
L(243)=3^{12}=531\,441.
$$
[The Lean theorem](../../proofs/Geometry/TorusFiveArborLoneCount.lean) also proves that every period is divisible by this number. The proof builds on [width 81](ternary-four.md). See the [verification guide](../verification.md) for the combined checks.

## 1. Why there was only one smaller candidate

The [prime-power reduction](../../proofs/Geometry/TorusFiveArborTwoPlaces.lean) gives $L(243)=3^h$ with $h\ge11$. The [two-digit construction](two-digit-threshold.md) extends the width-27 graph from exponent seven to exponent twelve. The only alternative is $h=11$. This would require 486 points at height $177\,147$ and hence a compatible graph $(x,3z(x))$ on 243 inputs.

By [exception243](../../proofs/Geometry/TorusFiveArborOnePlace.lean) there would be a residue $p$ and a single class of 27 inputs modulo nine such that
* the 216 other outputs $z$ agree with $p$ modulo 27,
* all 27 exceptional outputs differ from $p$ modulo nine.

Split by the first input digit. Call the group of 81 containing the exception marked. The other two groups are ordinary. Each group consists of three classes of size 27.

## 2. A restriction on either ordinary group

Use [the inherited direction counts](arbor.md). In an ordinary group the restricted outputs agree modulo nine. The two capacities at level zero are both 27. At level one exactly the 27 exceptional inputs outside the group contribute, all in one direction. Subtract the charge from 81 and divide by three. We get 18 and 27 in some order. At level two both capacities equal 27 since each outside point either differs earlier or agrees through the third digit. See [Lone.ordinary](../../proofs/Geometry/TorusFiveArborLone.lean).

Consequently the six capacities through level two sum to 153, leaving $297-153=144$. This permits more arrangements than the full-capacity case. Here is the local argument for this allowance.

1. Split the 81 inputs into three rows of 27 by the next input digit. Within a row, count the outputs by the first digit that can vary. The [first finite test](../../proofs/Geometry/TorusFiveArborShort.lean) leaves counts $(0,0,27)$, $(0,9,18)$ or $(0,12,15)$ in any order. The proof also records constraints on the next split. [Seven exclusions](../../proofs/Geometry/TorusFiveArborBans.lean) and [the row comparison](../../proofs/Geometry/TorusFiveArborShortList.lean) leave a common column containing either $(27,27,27)$ or a permutation of $(15,27,27)$.
2. In the mixed case consider the 15 entries from the smaller row. They all agree on the following digit. In each full row no more than 15 entries have this value. This follows from [the next split](../../proofs/Geometry/TorusFiveArborReportSix.lean). At least 24 of the 54 entries in the full rows therefore charge one of the two directions. After these charges their combined allowance is at most 30. The cost of the 15 entries exceeds the remaining budget in every such split by [three tests](../../proofs/Geometry/TorusFiveArborAlignSix.lean).
3. Thus **the ordinary group agrees on one further digit**. At the following digit, the possible counts in each row, up to permutation, are
$$
(3,12,12),\ (0,12,15),\ (0,13,14),\ (0,9,18),\
(3,6,18),\ (3,10,14),\ (4,10,13).
$$
For each occupied cell, the other two rows contribute 54 entries in three directions. Denote the two capacities at level three by $X,Y$, and the two corresponding charges at that cell by $a,b$. Write $s=X-a$, $t=Y-b$. The zero-direction charge is $54-a-b$, so $144-X-Y-(54-a-b)=90-s-t$ is left for the later levels. [The proof](../../proofs/Geometry/TorusFiveArborLimitSix.lean) uses integer division by three on each of $s,t,90-s-t$.
4. Neither $X$ nor $Y$ can be at most nine. Along any of the three parallel lines in that direction, one occupied cell contributes at most 18. With two or more occupied cells the sum is at most twice the direction capacity. Thus a capacity of nine or less would allow at most 54 entries in total. See [the parallel-line bound](../../proofs/Geometry/TorusFiveArborIncline.lean).
5. [Eleven constraints by cell size](../../proofs/Geometry/TorusFiveArborRejects.lean) follow by checking the possible states in the cost table. [The finite comparison](../../proofs/Geometry/TorusFiveArborFailsSix.lean) covers the 39 ordered forms of the seven triples, with a cyclic shift putting a smallest entry first in the first row. It rules out all four choices of intervals when each of $X,Y$ belongs to $[16,18]$ or $[25,27]$. [The transfer](../../proofs/Geometry/TorusFiveArborWithinSix.lean) keeps the integer rounding in this calculation.

Together these facts give [Ordinary.forced](../../proofs/Geometry/TorusFiveArborForcedSix.lean). At least one of the two capacities lies outside
$$
[0,9]\ \cup\ [16,18]\ \cup\ [25,27].
$$

## 3. Why the actual capacities cannot do that

Apply the extra digit of agreement to both ordinary groups. In the original coordinates each ordinary group agrees modulo 81. In the marked group each of the two ordinary classes of 27 agrees separately modulo 81 by the [repeated digit argument](../../proofs/Growth/TorusFiveRiseBill.lean). The exceptional class cannot contribute at level three since its outputs already differ modulo nine.

Now fix an ordinary group and look outwards in either direction at level three. Each outside class of size 27 contributes all its points or none. The input digit for the direction is fixed in a class and the outputs agree through the required digit. Thus each outside charge is a multiple of 27. From a starting capacity of 81, the restricted capacity is one of $27,18,9,0$.

In fact the contradiction still holds if the starting capacity is anywhere from 75 to 81. Subtracting a multiple of 27, truncating at zero and dividing by three always lands in the union of intervals excluded for the pair. This is [Lone.impossible](../../proofs/Geometry/TorusFiveArborLoneCount.lean). The original width has starting capacities 81, finishing the proof.

## 4. Extension to larger powers of three

The extension gives $9(3^A)^2\mid L(3^A)$ at every $A\ge4$. For $A\ge6$ suppose a graph exists at exponent $2A+1$. The [earlier result](one-place.md) locates the first changing digit at $A-4$, counting from zero. By [the sparse digit theorem](sparse-digit.md), in each group of 729, at most one class of 27 inputs can differ from a common digit shared across all groups.

Restrict to a group of 729. The first three direction levels have their full individual capacities. If there are neighboring groups at the preceding split, at most 27 points from each can contribute to a direction at level three on the majority class. Thus the inherited level-three capacities are at least $(729-54)/3=225$. This is [childSpace](../../proofs/Geometry/TorusFiveArborAdvanceSix.lean).

Choose the group of 243 containing the possible exception. The two other groups of 243 have a common digit each. The total level-two charge from their neighbors is at most 27 at every input and the charge in each direction is a multiple of 27. After dividing by three the two capacities sum to at least 153. The [previous uniformity argument](../../proofs/Geometry/TorusFiveArborUniform.lean) gives each group a further common digit. See [Unit6.outside](../../proofs/Geometry/TorusFiveArborUnitSix.lean).

Consequently, when passing to the selected group of 243, **each neighboring group contributes all 243 points or none** at level three. A capacity on a majority input therefore becomes zero or lies between 75 and 81. Zero also leads to the contradiction in Section 3, since its next restriction still has capacity zero. On those same majority inputs the earlier levels retain full capacities.

Suppose the selected group really has an exception. [The ordinary groups of 81](../../proofs/Geometry/TorusFiveArborMarked.lean) must agree internally through the required digit. [The comparison with the repeated pair](../../proofs/Geometry/TorusFiveArborMarkedSolid.lean) shows that the 216 ordinary outputs agree modulo 27 in the restricted coordinates. Now Section 3 applies even with the reduced capacities. Hence [the entire group of 729](../../proofs/Geometry/TorusFiveArborSolidSix.lean) agrees on the digit. [Induction through all the groups](../../proofs/Geometry/TorusFiveArborAdvanceSix.lean) contradicts the choice of a changing digit.

[The resulting lower bound](../../proofs/Geometry/TorusFiveArborNineTimes.lean) leaves exactly two candidates at width 729, namely $3^{14}$ and $3^{15}$. For powers of three the construction meets the new bound at 81 and 243.

## 5. Mixed widths

At any width $m$ divisible by 81 write $a=v_3(m)$. The [component theorem](../../TorusTransfer.lean) passes the lower bound $2a+2$ on the exponent of three to the period at width $m$. Combined with $m^2\mid2L(m)$, this gives $9m^2\mid2L(m)$.

Let $a=4$ or $5$. The two main results now give $h_a=h_{a-2}+5$ for $L(3^a)=3^{h_a}$. The [two-block argument](blocks.md) applies to every prime $p\ge41$. Hence $v_3(L(3^ap))=2a+1+\lceil\log_3(p+1)\rceil$. Also $2\cdot3^a\le p^2$ throughout this range, so the exponent of $p$ is two or three. When $2\cdot3^a<p$ the [large prime rule](../../graph-work/linear-range.md) gives exactly two. See [pairPeriod and the other statements](../../proofs/Geometry/TorusFiveArborPairTimes.lean).

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
