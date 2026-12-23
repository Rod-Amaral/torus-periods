# Seven binary values in a group of five

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> Research history. The [complete proof at 81](ternary-four.md) supersedes the earlier open cases. The [next two powers](full-proof-status.md) have separate results.

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the maximum size of a set of points with no three in line on the $m$-by-$n$ torus, and $L(m)$ for its least positive period in $n$ from height one. For a prime $p\ge41$ put
$$
 t=p+1,\qquad A=2^{\lceil\log_2t\rceil},\qquad B=3^{\lceil\log_3t\rceil}.
$$
**Theorem.** Suppose $A+3B<5t$. For $n\ge1$ coprime to $p$,
$$
  \tau(6p,np)=6t \iff 6AB\mid n \text{ or } 9AB\mid n.
$$
The least period $L(6p)$ is either $18ABp^2$ or $36ABp^2$. If also $3t\le 2A$ then
$$
  \boxed{L(6p)=18ABp^2}
$$
and every period is a multiple of this number.

| Width | Prime | Least period or two possibilities |
| ---: | ---: | ---: |
| 366 | 61 | 347,213,952 or 694,427,904 |
| 1,182 | 197 | 43,456,144,896 or 86,912,289,792 |
| 3,858 | 643 | 5,555,484,444,672 |
| 12,786 | 2,131 | 732,231,040,720,896 |

The [Lean proof](../../proofs/Growth/TorusFiveSlabExamples.lean) checks that the condition includes the [previous range](coupled.md) and that the last two examples fall outside it. We use the [reduction for six columns](six-prime.md) based on [Henriksson's product construction and period reduction](https://zenodo.org/records/24969680/files/Torus-Periods.pdf) and the [plane maximum of Misiak et al.](https://arxiv.org/pdf/1406.6713#page=2).

## 1. What to count

Use [the board with two sides](coupled.md). Each label has one point at every field column $u$ in $\mathbb F_3$ on each side $x,y$ in $\mathbb F_2$. The heights are residues modulo $2^a$ and $3^{b+1}$. A triple of distinct positions collinear in both components must have three different labels.

Assume $b\ge1$. Group the ternary prefixes modulo $3^b$ by their shorter prefix $P$ modulo $3^{b-1}$. Call the next digit after $P$ the group digit. Count the labels in $P$ at field column zero on each side. Let $s$ be the sum of those counts. Each count is at most three. A count of two forces both rows to stay in $P$, and three forces all three rows to have constant group digits.

On each side assign to $P$ all binary values confined to $P$ on that side, and also every binary value used there at column zero. Values at column zero on a given side are distinct. Hence these [enlarged sets](../../proofs/Growth/TorusFiveSlabBank.lean) remain disjoint across groups. Write $C$ for the sum of their sizes on the two sides. We prove
$$
 5s\le18+C.
$$
For $s\le4$ use $C\ge s$. For $s=6$ use the previous $C\ge12$. When $s=5$, name the side with three labels $x$. If the two rows on $y$ have constant group digits the [previous count](../../proofs/Growth/TorusFiveSlabSolid.lean) gives $C\ge8$. It remains to obtain seven when both rows on $y$ vary.

## 2. Why the third row stays separate

By [the crossing lemma](coupled.md), both varying labels $i,j$ are present on $x$. Let $k$ be the third label on $x$. The two group digits of $i,j$ on each side form a fixed two-element set. If both digits are common to the two sets, the [selection argument](../../proofs/Growth/TorusFiveSlabEight.lean) costs at least four values for each digit. The two counts are disjoint on each side, so $C\ge8$.

Suppose the sets meet only at $c$, the digit of $i$ on $x$. Then the digit of $j$ on $x$ never occurs for $j$ on $y$. We show that **every binary value of $k$ on $x$ is confined to this group**.

Suppose $k$ at column $u$ shares its binary value with a label $\ell$ on $x$ at column $v$ outside $P$. The constant row of $k$ and the two-row rule give a first separating digit $d<b-1$ between the two rows, fixed on each row. Neither $k$ nor $\ell$ can have a point on $y$ in their common prefix of length $d$. Indeed, comparison with row $j$ on $y$ would force that whole row to have the common prefix and a constant digit at $d$. The line through the two points in the plane of field column and digit $d$ meets every constant digit row. This lifts to a forbidden triple because the first two binary values coincide. See [the exclusion argument](../../proofs/Growth/TorusFiveSlabAvoid.lean).

Induct on the shared binary prefix of $k,\ell,j$ starting with length zero. As in [the earlier proof](coupled.md), the next bit $\beta_r(w)$ for label $r$ at column $w$ is the same on both sides. For fixed $s_0$ the choices of sides $s_0+\beta_r(w)$ lie on a binary line. We claim $\beta_k=\beta_j$ pointwise. Otherwise one such selection takes $k$ on $x$ and $j$ on $y$ somewhere. The common prefix $P$ forces this selection to take $k$ on $x$ throughout. Thus the selected row of $j$ must have constant group digit. It cannot switch to $x$ because the digit there is absent on $y$, and staying on $y$ contradicts variation. See [the bit comparison](../../proofs/Growth/TorusFiveSlabMoving.lean).

At $v$, the selection taking $\ell$ on $x$ takes either $k$ on $x$ or $j$ on $y$. Both have the common prefix of length $d$. Since $\ell$ on $y$ avoids it, the selection must keep $\ell$ on $x$ throughout. Thus $\beta_\ell$ is constant. The shared binary value gives $\beta_k(u)=\beta_\ell(v)=\beta_\ell(u)$. Selecting both on $x$ at $u$ likewise makes $\beta_k$ constant. All three rows share the next bit. Continuing through all bits contradicts distinct binary values at column zero on $x$. This completes [the induction](../../proofs/Growth/TorusFiveSlabThird.lean).

## 3. The count of seven

Select the entries of $i,j$ of digit $c$ on each side. As in [the previous count](coupled.md), they consume at least four binary values in total. The unselected digit on $y$ adds one. Pick a column $w$ in which $i$ on $y$ has digit different from $c$, necessarily the digit of $k$ on $x$.

On $x$, the points of $j,k$ at $w$ have different binary values. Both are confined to $P$, by the two-sided presence of $j$ and Section 2 for $k$. The value of $j$ is excluded from the selected values by the previous argument. If the value of $k$ occurred at a selected position of $i$ on $x$, these two points and $i$ on $y$ at $w$ would form a forbidden triple. Indeed the latter point shares the column and prefix through the group digit with $k$, and the selected point has a different group digit. Thus [two further values](../../proofs/Growth/TorusFiveSlabMore.lean) are necessary on $x$, giving [at least seven](../../proofs/Growth/TorusFiveSlabSeven.lean).

Summing gives $10t\le18\cdot3^{b-1}+2\cdot2^a$, hence
$$
  5t\le 2^a+3\cdot3^b.
$$
The case $b=0$ cannot accommodate two labels. This [necessary condition](../../proofs/Growth/TorusFiveSlabMerged.lean) excludes a board at $2^a=A$ and $3^b=B$ in the stated range. The six-column reduction gives the theorem. A gap remains to the sufficient condition $A+B\ge3t$.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
