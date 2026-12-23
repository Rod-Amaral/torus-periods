# An exact height threshold from the two-color exception at 13

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> Research history. The [complete proof at 81](ternary-four.md) supersedes the earlier open cases. The [next two powers](full-proof-status.md) have separate results.

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the maximum size of a set of distinct points on the $m$ by $n$ torus with no three on the image of one integer line. Write $L(m)$ for its least positive period in the height starting at height one.

## Two examples

For $p=163$ or $167$ take any $n\ge1$ coprime to $p$. Then

$$
 \tau(26p,np)=26(p+1)
 \quad\Longleftrightarrow\quad
 2\,249\,728\mid n \quad\text{or}\quad 7\,311\,616\mid n .
$$

This determines all heights giving equality in this range. Smaller maxima may still change when the height is multiplied by two. The [Lean proof](../../proofs/Growth/TorusFiveInkDemo.lean) leaves three possible periods for each width.

| Width | Possible least periods |
| ---: | :--- |
| 4,238 | 777,049,302,016 or twice or four times that number |
| 4,342 | 815,654,634,496 or twice or four times that number |

## A formula for the heights

Take primes $q=13$ or $q\ge17$, and $p\ge12q+4$. Set $t=p+1$, $b=\lceil\log_q t\rceil$, $B=q^b$ and assume $2(B-t)<q-2$. Put
$$
 c_q=\begin{cases}4 & q=13,\\ q-1 & q\ge17,\end{cases}
 \quad C=t+c_q\max(0,2t-B),\quad A(z)=2^{\lceil\log_2 z\rceil}.
$$
For all $n\ge1$ coprime to $p$,
$$
 \boxed{\quad\tau(2qp,np)=2qt
 \quad\Longleftrightarrow\quad A(C)qB\mid n \quad\text{or}\quad A(t)q^2B\mid n.\quad}
$$

See the [case of 13](../../proofs/Growth/TorusFiveInkHeights.lean) and [the other primes](../../proofs/Growth/TorusFiveInkMixed.lean). The proof uses the [projection and amplification arguments of Henriksson](https://zenodo.org/records/24969680/files/Torus-Periods.pdf), the [plane maximum of Misiak et al.](https://arxiv.org/pdf/1406.6713#page=2) and the [universal label test](universal.md). Removing extra coprime factors gives a [necessary condition](../../proofs/Growth/TorusFiveInkSeparate.lean) that $A(t)qB\mid n$. At one more factor of $q$, [mixing labels](mixing.md) already suffices. At exactly $qB$ in the $q$ component the task is to support $t$ labels on width $2q$ and height $UqB$ with binary height $U=2^a$. Each label has one position for each of the $2q$ columns. A collinear triple of distinct indices must have three distinct labels.

By [pairing constant rows](relay.md), on each binary side at least $t-\lfloor 2(B-t)/(q-2)\rfloor=t$ rows have a common height modulo $B$ across all field columns. A matched pair consists of such rows on opposite sides with the same prefix modulo $B$. At least $\max(0,2t-B)$ pairs match. The binary heights of each matched row are exclusive to its label on its side. At $q\ge17$ each matched row uses $q$ heights, giving $U\ge C$. Conversely use $\max(0,2t-B)$ labels in the order that spends $q$ binary heights and one prefix, with the others spending one binary height and two prefixes. This is the earlier mixing construction.

## Why the number at 13 is five

In fact for arbitrary $b\ge1$ with $t=13^b$, the grid of width 26 and height $U\cdot13^{b+1}$ supports $t$ labels **if and only if $U\ge5t$**. More generally, for $3\le t\le B=13^b<t+6$, the sharp bound is $U\ge t+4\max(0,2t-B)$. The construction works for any $3\le t\le B$ under this bound.

### Lower bound

A matched pair gives two graphs of parabolas over the field of order 13, using the last height digit. The [two-color argument](relay.md) shows that in suitable common affine coordinates the graphs must coincide or be the pair
$$
 F(u)=u^2,\qquad G(u)=-u^2.
$$
For disjoint graphs the size estimate of [the earlier proof](meld.md) suffices. When they intersect, the [22 finite checks](../../proofs/Growth/TorusFiveInkCases13.lean) exclude every normalized pair of different graphs except this one. If every admissible coloring is constant on the points off the intersection, induction forces all their binary digits to agree, contradicting a secant through the other graph. See [the reduction](../../proofs/Growth/TorusFiveInkOpposed.lean).

Equal graphs require all 13 heights within a row. In the exceptional pair take the five inputs
$$
 0,\ 4,\ 6,\ 7,\ 9.
$$
The secant through **any two** of these points on $F$ meets $G$. Giving the two points the same binary height would make their binary projections equal, causing a forbidden triple with the point on $G$. Hence at least five heights are needed. Reversing the roles gives the same bound on the other side. Lean [checks the ten pairs and the resulting count](../../proofs/Growth/TorusFiveInkFive.lean).

### Construction attaining the bound

Put $d=\max(0,2t-B)$ and $N=U/4$. Here $U$ is a power of two at least three. Number the labels $l=0,\ldots,t-1$ and write $x=0,1$ for the binary side and $0\le u\le12$ for the field column. Use
$$
 Z_l=d+\lfloor l/4\rfloor+N(l\bmod4).
$$

* For $l<d$ use the same prefix $l$ on both sides and final digit $(-1)^xu^2$ modulo 13. At $u=0$ use binary height $Z_l$. For $u\ne0$ take $c=x$ if $u^6=1$ modulo 13, and $c=1-x$ otherwise. Use binary height $l+N(c+2\mathbf1_{u>6})$.
* For $l\ge d$ use prefix $l$ on side zero and $t+l-d$ on side one. Use final digit $u^2$ and binary height $Z_l$ everywhere.

In either case the 13-component height is the prefix plus $B$ times the last digit. The inequalities $2t-d\le B$ and $t+4d\le U$ provide the room. In particular $d+\lfloor l/4\rfloor<N$. See [the assignment](../../proofs/Growth/TorusFiveInkKit.lean).

For two positions on opposite sides with equal binary height modulo $N$, any third point on their binary line agrees modulo $N$ as well. This works also modulo $2N$ and $4N$ if the pair agrees to those levels. Within a special label $l<d$, this gives a short list of necessary conditions. If both inputs are zero, so is the third. If both are nonzero then the third is nonzero and preserves each common low bit of the last two binary digits. The [finite check](../../proofs/Growth/TorusFiveInkSite.lean) excludes a vanishing field determinant under these conditions for all three cyclic orders of a distinct triple.

Suppose two positions of the same label lie on a line with a third index. If their field columns differ and their prefixes agree, the 13-component forces the third prefix and hence its label. If their field columns agree, they are on opposite binary sides with the same status in the assignment. Their binary prefixes force the label, using both remaining bits for values of the form $Z_l$. The same binary argument covers different prefixes within an ordinary label. Thus it suffices to check triples inside one label. For an ordinary label, a pair on one side forces the third to that side and the parabola excludes the triple. See [binary consistency](../../proofs/Growth/TorusFiveInkTie.lean), [the triple proof](../../proofs/Growth/TorusFiveInkSiteCap.lean) and [the final assembly](../../proofs/Growth/TorusFiveInkBuild.lean).

## What the two branches force about the period

When $A(C)>A(t)$, halving $A(C)$ at the first successful height destroys equality. At this reduced binary height, multiplying by $q$ restores equality. These two changes and the known factor $p^2$ give
$$
 p^2 A(C) q^2 B\mid L(2qp).
$$
See [the two jumps](../../proofs/Growth/TorusFiveInkJump.lean). The [general upper bound](adding-a-prime.md) is $L(2qp)\mid p^2 A(qt) q^2 B$. For the two examples $A(C)=1024$ and $A(qt)=4096$.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
