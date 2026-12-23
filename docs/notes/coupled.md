# Counting opposite rows together at widths $6p$

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> Research history. The [complete proof at 81](ternary-four.md) supersedes the earlier open cases. The [next two powers](full-proof-status.md) have separate results.

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $p\ge41$ be prime, $t=p+1$, $A=2^{\lceil\log_2 t\rceil}$ and $B=3^{\lceil\log_3 t\rceil}$. Write $L(m)$ for the least positive period in height of the no-three-in-line maximum $\tau(m,n)$ on the torus of width $m$.

**Theorem.** If $A+4B<6t$ and $3t\le2A$, then
$$
 \boxed{L(6p)=18ABp^2.}
$$
Every period is a multiple of this number. Under the first inequality alone, either this number or twice it is the least period. For every $n\ge1$ coprime to $p$, the first inequality also gives
$$
  \tau(6p,np)=6t \quad\Longleftrightarrow\quad 6AB\mid n\ \text{or}\ 9AB\mid n .
$$

| Width | Prime | Least period |
| ---: | ---: | ---: |
| 3,954 | 659 | 5,835,402,528,768 |
| 12,846 | 2,141 | 739,119,347,490,816 |

The [Lean proof](../../proofs/Growth/TorusFiveSlabRange.lean) checks that the new range contains the [previous one](relay.md) and that both examples lie outside the previous test. The step from a grid of labels to periods uses the [earlier six-column argument](six-prime.md) based on [Henriksson's product construction and period reduction](https://zenodo.org/records/24969680/files/Torus-Periods.pdf) and the [plane maximum of Misiak et al.](https://arxiv.org/pdf/1406.6713#page=2).

## 1. Why changing a digit forces a label across

Use [the board formulation](relay.md) with $t$ labels and two sides $x,y$ in $\mathbb F_2$. Each label on a given side has one point at every field column $u$ in $\mathbb F_q$. Its binary height is modulo $2^a$ and its other height is modulo $q^{b+1}$. On three distinct positions collinear in both components, all three labels must be distinct.

The following lemma holds for every odd prime $q$. Fix a prefix of $d<b$ digits in the $q$-component. Call a label present on one side if its entire row on that side has this prefix. Suppose label $i$ is present on side $x$ and its digit at position $d$ varies across the field columns. If at least three labels are present on side $y$, then **$i$ is present on side $y$**.

First recall the [two-row rule](../../proofs/Growth/TorusFiveRelayFold.lean). In a selection of one side per label and field column whose binary points lie on one line, two distinct labels agreeing on a prefix in one field column share that prefix throughout the selection. At their first differing digit they take an unordered pair of values independent of the field column. In particular if one of two present labels is constant in digit $d$, so is the other. See [the consequences for a chosen prefix](../../proofs/Growth/TorusFiveSlabRoom.lean).

A side with three present labels forces each present row to be constant at digit $d$, by [the common digit argument](../../proofs/Growth/TorusFiveRidgeBranch.lean). At most two labels can therefore be present on $x$. Suppose $i$ is absent on $y$. Then at least two labels $j,k$ are present on $y$ and absent on $x$. For each of these three labels, absence from the opposite side means that *no* point on that side has the prefix, by the two-row rule.

Suppose all three labels share their low $r$ binary digits, starting at $r=0$. At the next bit, each label has the same bit $\beta_i(u)$ on both sides at a fixed column. Selecting the side given by $s+\beta_i(u)$ for fixed $s$ gives a binary line. These are [the binary digit properties](../../proofs/Growth/TorusFiveRidgeBit.lean).

If $\beta_i(u)\ne\beta_j(u)$ somewhere, one such line selects $i$ on $x$ and $j$ on $y$ there. The shared prefix forces those same side choices in every column. But one of the selected rows varies at digit $d$ and the other is constant, a contradiction. Thus all three bit functions agree pointwise. Selecting $j,k$ on $y$ at one field column forces both of them to stay on $y$, so the common bit is constant. This extends the shared binary prefix. At $r=a$ it contradicts distinct binary heights in one column on one side. This proves the lemma. See [the bit calculation](../../proofs/Growth/TorusFiveSlabTie.lean), [the induction](../../proofs/Growth/TorusFiveSlabTwo.lean) and [the general crossing statement](../../proofs/Growth/TorusFiveSlabCross.lean).

## 2. A local count for three field columns

Now take $q=3$, $b\ge1$. Group the ternary prefixes modulo $3^b$ by their shorter prefix $P$ modulo $3^{b-1}$. Count the labels in each group on each side at field column zero. At least two such labels force each to be present throughout the group by the two-row rule. [At most three](../../proofs/Growth/TorusFiveSlabInside.lean) occur per side and three force constant prefixes. Let $s$ be the sum of the two counts.

Assign to the group on each side the binary heights used there and nowhere outside the group on that side. These sets of heights are disjoint between groups. A label present on both sides has every height on both sides assigned to the group. Indeed an occurrence of the same height outside the group on the same side would form a forbidden triple with the point of the original label in the same field column on the opposite side. See [the disjoint sets and the assignment](../../proofs/Growth/TorusFiveSlabPool.lean).

Let $C$ be the number of assigned heights on the two sides together, counting the sides separately. We show $6s\le24+C$. For $s\le4$ this is immediate. Otherwise one side has three labels and the other has two or three.

* If the rows on both sides have constant prefixes, each on the smaller side matches a row on the full side. Each match costs at least four binary heights. By [exclusivity](../../proofs/Growth/TorusFiveRelayReserve.lean) they are all counted without overlap. This gives [eight or twelve](../../proofs/Growth/TorusFiveSlabSolid.lean), respectively.
* If the smaller side has two labels with varying digit, both labels are present on the full side by Section 1. A variation in just one of the two rows is impossible by the two-row rule. Retain the same two labels on each side. Their unordered pair of digits just after $P$ is constant as a set on each side. Two pairs of digits in a three-element field [must intersect](../../proofs/Growth/TorusFiveSlabDuo.lean).

Choose a digit in the intersection. At each field column on each side take the position with this digit, allowing the selected label to vary. Within each side choose a largest subset of the three positions at a common binary height. The two subsets together are collinear in the binary component. All use the same ternary prefix and only two labels, so after removing that prefix their final digits and columns must form an arc in the plane of order three. This gives at most four positions. For three positions the largest equal-height subset plus the number of distinct heights is at least four. Thus the six selected positions require [at least four heights between the sides](../../proofs/Growth/TorusFiveSlabPick.lean).

On either side a point of the other digit cannot reuse one of the selected heights. Otherwise the pair and the selected opposite point in the field column of the selected member form a forbidden triple. This [adds one height per side](../../proofs/Growth/TorusFiveSlabCost.lean). We obtain $C\ge6$ for $s=5$, as needed.

## 3. Summing

There are $3^{b-1}$ groups, their $s$ values sum to $2t$ and their $C$ values sum to at most $2\cdot2^a$. Hence
$$
 12t\le 24\cdot 3^{b-1}+2\cdot 2^a,\qquad
 6t\le 2^a+4\cdot 3^b .
$$
See [the count](../../proofs/Growth/TorusFiveSlabBudget.lean). The case $b=0$ cannot support two labels. Substituting $2^a=A$ and $3^b=B$ rules out the minimum pair of exponents under the strict inequality in the theorem.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
