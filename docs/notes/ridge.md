# Least periods near powers of an odd prime

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the maximum size of a set of points with no three on the image of an integer lattice line on the $m$-by-$n$ torus. Write $L(m)$ for its least period in positive heights.

## 1. A formula with a numerical test

Let $q\ge89$ and $p\ge12q+4$ be primes, and put
$$
t=p+1,\qquad k=\lceil\log_2(qt)\rceil,\qquad b=\lceil\log_q t\rceil .
$$
If
$$
2^{k-1}+(q+8)(q^b-t)<qt,
$$
then
$$
\boxed{L(2qp)=2^k q^{b+2}p^2.}
$$
This is the [least period of the full sequence](../../proofs/Growth/TorusFiveRidgeFormula.lean), including divisibility of every period. It attains the upper end of the earlier [large-prime bounds](adding-a-prime.md). The numerical test is sufficient. Failure of the test does not determine the answer.

More generally take $a,b\ge0$. Every prime $p\ge12q+4$ satisfying
$$
2^a+(q+8)q^b<(2q+8)(p+1),\qquad q(p+1)\le 2^{a+1},\qquad p+1\le q^b
$$
has $L(2qp)=2^{a+1}q^{b+2}p^2$. The [interval theorem](../../proofs/Growth/TorusFiveRidgeFormula.lean) gives these examples for $q=89$.

| Every prime $p$ in | Least period for width $178p$ |
| ---: | ---: |
| 5,540 through 5,889 | $2^{19}89^4p^2$ |
| 6,949 through 7,920 | $2^{20}89^4p^2$ |
| 548,045 through 704,968 | $2^{26}89^5p^2$ |

[Concrete examples checked in Lean](../../proofs/Growth/TorusFiveRidgeExamples.lean) include the primality tests.

| Width | Prime $p$ | Least period |
| ---: | ---: | ---: |
| 989,146 | 5,557 | 1,015,805,915,901,727,342,592 |
| 1,236,922 | 6,949 | 3,176,907,450,870,494,396,416 |
| 97,554,502 | 548,059 | 112,560,120,249,106,870,294,299,017,216 |

## 2. Two heights succeed and their greatest common divisor fails

Put $A=2^a$, $B=q^b$ in the interval theorem. The new obstruction is
$$
\tau(2qp,AqBp)=2qt \quad\Longrightarrow\quad qt\le A+(q+8)(B-t).
$$
Here $B\ge t$. The other two inequalities in the interval theorem give $qt\le2A$ and $A+(q+8)(B-t)<qt$. In particular $A\ge t$ and $qB\ge 2t$.

[Henriksson's product construction](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=3) and [the prime-plane maximum of Misiak et al.](https://arxiv.org/pdf/1406.6713#page=2) give $2qt$ points at heights $2AqBp$ and $Aq^2Bp$. Use the $q$-component before the binary one in the first case, and the reverse order in the second. The projection bound proves equality. See [the two orders](../../proofs/Growth/TorusFiveRidgeHeight.lean).

A period $M$ reduces every height $n$ to $\gcd(n,M)$ without changing $\tau$. If two heights $n$ and $rn$ for a prime $r$ give different maxima then $M$ must contain at least as many factors of $r$ as $rn$. The failure at $AqBp$ forces both $2A\mid M$ and $q^2B\mid M$. The large-prime bounds already require $p^2\mid M$ and give a period dividing the product of those three factors. See [the forced factors](../../proofs/Growth/TorusFiveRidgeForce.lean) and [matching upper bound](../../proofs/Growth/TorusFiveRidgeCeiling.lean).

## 3. Prefixes and labels

By the [universal test](universal.md), reaching $2qt$ at height $AqBp$ gives $t$ labels on the $2q$-by-$AqB$ grid. A label occurs once in each column, and any three distinct indices on a common line have three different labels. Use binary column $x$, field column $u$ modulo $q$, binary height $S$ modulo $A$ and height $H$ modulo $qB$. Prefix means $H\bmod B$. For label $i$, row $(i,x)$ ranges over the $q$ values of $u$. See [the table](../../proofs/Growth/TorusFiveRidgeBoard.lean).

For a fixed $x$, let $s_x$ count the rows that have just one prefix. Splitting the labels by successive common digits, as in [the argument for three](fair.md), gives
$$
qt\le 2B+(q-2)s_x .
$$
Indeed at least three labels in a common branch guarantee that the next digit is constant on each of their rows. A branch cut short with at most two labels has at least $q$ leaves. A leaf has at most one label, since two rows at one prefix would give $2q$ points in a plane holding only $q+1$. See [the split](../../proofs/Growth/TorusFiveRidgeBranch.lean) and [count](../../proofs/Growth/TorusFiveRidgeLoss.lean).

Keep the $g$ labels with both rows constant in prefix. Thus
$$
(q-2)(t-g)\le4(B-t).
$$
If a row of a retained label has the same prefix as a retained row on the opposite side, every binary height it uses is exclusive to that label on its own side among the retained labels. The [binary induction](fair.md) works for any odd prime $q$. Its two ingredients are the [first digit of difference](../../proofs/Growth/TorusFiveRidgeFar.lean) and [equal binary digits on the linked rows](../../proofs/Growth/TorusFiveRidgeLink.lean). See [exclusivity](../../proofs/Growth/TorusFiveRidgeLock.lean).

## 4. A common prefix costs a full field of binary values

Remove a matched prefix from its two rows and take the final digit. The two graphs over the field of order $q$ are arcs, since each row has a single label and a fixed binary column. Every secant of two positions on one graph through a point on the other graph rules out binary collinearity of those three indexed points. The indices use at most two labels.

This is exactly the hypothesis of the [two-color argument](duo.md) applied to successive binary digits. It forces the two final-digit graphs to **coincide** when $q\ge89$. For any two different columns in the first row, the first point has a matching field point in the second row. These three field points are collinear. Equal binary heights for the two columns in the first row would also give binary collinearity. Consequently that row uses $q$ distinct binary values, as does the other. See [the application to the two graphs](../../proofs/Growth/TorusFiveRidgeColor.lean).

## 5. The final count

For each retained row count all its binary values when its prefix is shared. Count one fixed representative otherwise. These [sets are disjoint on each side](../../proofs/Growth/TorusFiveRidgeGrant.lean). The total is at most $2A$. Every prefix used on both sides contributes $2q$, and one used on just one side contributes one. Thus the contribution per prefix plus $2(q-1)$ is at least $2q-1$ times the number of rows using the prefix. This gives
$$
(2q-1)g\le A+(q-1)B .
$$
Substituting the bound on $t-g$ and using $4(2q-1)\le9(q-2)$ yields $qt\le A+(q+8)(B-t)$, as required. See [the sum](../../proofs/Growth/TorusFiveRidgeBudget.lean) and [the obstruction](../../proofs/Growth/TorusFiveRidgeLimit.lean).

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
