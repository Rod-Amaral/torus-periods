# A forced extra factor of six

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $\tau(m,n)$ be the largest size of a set of points with no three on the image of an integer lattice line on the $m$-by-$n$ torus. Let $L(m)$ be the least period in positive heights. For a prime $p\ge41$ write
$$
t=p+1,\quad A=2^{\lceil\log_2 t\rceil},\quad B=3^{\lceil\log_3 t\rceil},\quad D=3AB.
$$
The [previous result](six-prime.md) gave a test involving one value of $\tau$ and a sufficient condition for that test to succeed. Here is a range where it must fail.

## 1. Least periods

If $A+13B<15t$, then for every positive $n$ coprime to $p$,
$$
\tau(6p,np)=6t \quad\Longleftrightarrow\quad 2D\mid n\ \text{or}\ 3D\mid n .
$$
The indicator of $\tau(6p,p+p^2k)=6t$ has least period $6D$ in $k\ge0$. This forces $6Dp^2\mid L(6p)$. In fact $L(6p)$ is either $6Dp^2$ or $12Dp^2$. If also $3t\le 2A$, then
$$
\boxed{L(6p)=6Dp^2=18ABp^2.}
$$
See [the Lean proof and examples](../../proofs/Growth/TorusFiveFairExact.lean). The least-period statement uses actual sets, holds from height one and includes divisibility of every period.

| Width | Prime | $A$ | $B$ | $L(6p)$ |
| ---: | ---: | ---: | ---: | ---: |
| 474 | 79 | 128 | 81 | 1,164,720,384 |
| 13,074 | 2,179 | 4,096 | 2,187 | 765,589,020,696,576 |
| 118,086 | 19,681 | 32,768 | 19,683 | 4,496,846,417,812,979,712 |

At width 1,446 the first test succeeds in forcing the extra six, but $3t>2A$. The two remaining possibilities are 65,035,851,264 and 130,071,702,528. Width 498 falls outside this obstruction.

## 2. Counting labels near the ternary limit

The new step is the following [necessary condition](../../proofs/Growth/TorusFiveFairBudget.lean). Put $A=2^a,B=3^b$ for arbitrary nonnegative $a,b$. Suppose the $6$-by-$3AB$ grid supports $t\ge3$ labels, six positions per label, with any collinear triple of distinct indices forced to have three different labels. Then
$$
15t\le A+13B .
$$
By the [universal test](universal.md), reaching $6t$ at $6p$ by $Dp$ in Section 1 would give exactly such labels. The projection and labeled product method comes from [Henriksson, Lemma 3 and Theorem 4](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=3). The prime-plane bound is due to [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2).

Use the Chinese remainder theorem to write a position of label $i$ with columns $x\in\mathbb F_2,u\in\mathbb F_3$ as $(x,S)$ in the binary component and $(u,H)$ in the ternary component. There is one position per label and column pair. Indeed each of the six columns has at most $t$ positions, and any column of size at least three has distinct labels. See [the indexing proof](../../proofs/Growth/TorusFiveFairBoard.lean).

A row $(i,x)$ has three positions, one for each $u$. Its ternary prefix at $u$ is $H\bmod B$. Call the row constant in prefix when these three agree. Write $e(i,x)$ for such a prefix. At fixed $x$, two such rows have different prefixes. Otherwise all six positions reduce, after stripping the prefix, to a set with no collinear triple in the plane of order three, which holds at most four. The [lifting argument](../../proofs/Growth/TorusFiveFairLift.lean) works on indexed points and also excludes coincidences.

For each $x$, at most $2(B-t)$ rows have variable prefix. To see this, organize the labels by successive ternary digits, starting with the least significant digit. In a group of at least three labels with the same first $d$ digits at all positions, the next digit must be constant within each row. After removing the common digits this is the [common-digit lemma](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusPowerLabels.lean), applied on the ternary component since the binary column is fixed. Split into three groups according to that digit and repeat. If a node stops early with at most two labels and at least three available prefixes, it contains at least one unused unit of capacity and at most two rows of variable prefix. At depth $b$ there is at most one label. Summing gives the asserted loss, formalized by [splitting](../../proofs/Growth/TorusFiveFairBranch.lean) and [induction](../../proofs/Growth/TorusFiveFairLoss.lean).

Retain labels with both rows constant in prefix. Their number $g$ satisfies $g\ge t-4(B-t)$. The rest of the proof shows $3g\le A+B$.

## 3. When binary values cannot be shared

For each retained row count the distinct binary values used by its three positions. Call a row paired if its prefix occurs at the opposite $x$ among retained rows. Two paired rows with the same prefix use **at least four binary values in total**, counting separately on the two sides. Otherwise one row uses one value and the other at most two. Choose three positions in the first and two with equal binary value in the second. Every triple among the five has two identical binary points, so is collinear in that component. Removing the common ternary prefix would give five positions with no collinear triple in the plane of order three. See [the cost lemma](../../proofs/Growth/TorusFiveFairCost.lean).

The main issue is reuse across different labels on the same side. We prove that **every binary value of a paired row is exclusive to that label on its side among retained rows**. For an unpaired row we only count the value at $u=0$, which also cannot be shared with another row at $u=0$.

Write $x,y$ for the distinct binary columns. Suppose rows $(i,x),(j,x)$ with distinct labels share a binary value at $u,v$, respectively. Consider the first trit where their prefixes differ. Their shared lower trits define a branch. The opposite row $(i,y)$ lies outside this branch. Indeed, if it were inside, a line through the first two positions would meet it at some $w$. After stripping the shared trits, the line has the form $u'=cH'+d\bmod 3$, where $H'$ is the remaining height. The two differing trits determine $c,d$, and the opposite row has fixed next trit, so this gives $w$. The binary points of the first two positions coincide, a contradiction. The same holds for $(j,y)$. See [the line calculation](../../proofs/Growth/TorusFiveFairRay.lean) and [branch separation](../../proofs/Growth/TorusFiveFairFar.lean).

In particular, at any common ternary column $r$, the two positions from $(i,x),(j,x)$ lie on a ternary line with every position of $(i,y)$ or $(j,y)$. To see this, use the earlier trit where the outside row first differs. The first two positions have the same trit and column there. This already rules out sharing at $u=v$.

Suppose $(i,x)$ is paired to $(k,y)$. The two outside rows above show that $i,j,k$ are distinct. We show by induction that **all eighteen binary heights agree modulo $2^d$**, for $0\le d\le a$. The statement at zero is automatic.

After removing the common $d$ digits, let $\beta_i(r)$ be the next binary digit at ternary column $r$. It is independent of the side by the common-digit lemma on the binary grid with three labels at fixed $r$. The same applies to $j,k$. The two classes given by $x'-\beta_\ell(r)$ are binary lines. We use these facts in [the binary step](../../proofs/Growth/TorusFiveFairBit.lean).

* If $\beta_i(r)\ne\beta_k(r)$ at some $r$, then $(i,x,r)$ and $(k,y,r)$ lie in the same class. Their ternary prefixes agree, and both opposite rows have different prefixes. Every position in the opposite rows must avoid this class by the same ternary line argument. Consequently all of $(i,x),(k,y)$ lies in the class. Removing their common prefix puts six positions with no collinear triple in a plane holding four. Thus $\beta_i(r)=\beta_k(r)$ for every $r$. See [the link](../../proofs/Growth/TorusFiveFairLink.lean).
* At column $v$, the class of $(j,x,v)$ contains either $(i,x,v)$ or $(k,y,v)$, since their digits agree and their sides differ. Either partner is in the branch opposite $(j,y)$. Every position of $(j,y)$ must avoid this class, so $\beta_j$ is constant.
* The original shared binary value makes $\beta_i(u)=\beta_j(v)=\beta_j(u)$. Now the class of $(i,x,u),(j,x,u)$ excludes all of $(i,y)$. Hence $\beta_i$ is constant as well, and all three labels have the same next digit.

At $d=a$ all binary values agree, contradicting the impossibility of sharing at a common ternary column. This proves [exclusivity](../../proofs/Growth/TorusFiveFairLock.lean).

## 4. Adding the counts

On each side count all binary values of paired rows and one representative from every other retained row. By exclusivity the total over both sides is at most $2A$. At each ternary prefix, if there are two rows the contribution is at least four. If there is one it contributes at least one. In either case, and also for an empty prefix, the contribution plus two is at least three times the number of rows. Summing gives $2A+2B\ge 6g$. Combine this with the bound on $g$ to get $A+13B\ge15t$. See [disjointness](../../proofs/Growth/TorusFiveFairGrant.lean) and [the final sum](../../proofs/Growth/TorusFiveFairBudget.lean).

The sufficient condition $A+B\ge3t$ from [the construction](six-prime.md) and this necessary condition still leave a gap. The stronger necessary condition $A+B\ge3t$ follows here when all rows are constant in prefix.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
