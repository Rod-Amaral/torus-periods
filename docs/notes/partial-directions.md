# Partially filled directions and the width 81 obstruction

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> Research history. The [complete proof at 81](ternary-four.md) supersedes the earlier open cases. The [next two powers](full-proof-status.md) have separate results.

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

The [search at width 81](width-eighty-one.md) suggested $L(81)=59\,049$. The [subsequent proof](ternary-four.md) excluded a graph at height $19\,683$. We give a necessary condition on such a graph and a bound for all odd primes. The following arguments are checked in Lean independently of the C++ searches.

## Partial loads

For odd $p$ consider the compatible graph $(x,pz(x))$ on a torus of width $p^A$ and height $p^N$, $N>A$. We use the [graph criterion](two-digit-threshold.md). Compatibility means congruence of inputs modulo any power of $p$ implies congruence of their outputs $z$ modulo that power. Suppose no three points on the graph are collinear.

Fix $x$. An input $y\ne x$ with $j=v_p(y-x)$ contributes weight $p^j$ to the class $(d,r)$ where
$$
 z(y)-z(x)\equiv p^d r(y-x)\pmod {p^{j+d+1}}.
$$
Here $0\le d\le b=N-A-1$ and $r\in\mathbb F_p$. Use zero only at $d=b$. The classes partition the contributions. Every class has load $L_x(d,r)$ at most $H=p^{A-1}$, and the total is $A(p-1)H$.

A class can lose some of its capacity even when it contains points. Define
$$
G_x(d,r)=\max_{y:\ z(y)\equiv z(x)\bmod p^d}
\big(L_y(d,r)-L_x(d,r)\big),\qquad W_x=\sum_{d,r}G_x(d,r).
$$
The gap is nonnegative because the maximum includes $x$. For every input,
$$
W_x/H\le (N-2A)(p-1)+1.
$$
This follows by subtracting the total load from the total capacity. In particular at $N=2A+1$ the budget is $p$.

The advantage over just counting missing directions is that the normalized gaps survive when we pass from a smaller graph back to the original graph. On the branch $x=i+pu$ remove the lowest input and output digits. For two inputs in this branch with reduced outputs equal modulo $p^d$, the contributions from outside the branch agree in direction $(d,r)$. They cancel on subtraction. Internal contributions scale by $p$, exactly the change in $H$. If every pair gains a digit of agreement we may also remove one output digit and shift the direction levels. See [the comparison lemmas](../../proofs/Growth/TorusFiveSlackStep.lean) and [the sum bound](../../proofs/Growth/TorusFiveSlackSum.lean).

## What the gaps cost

For every odd prime and $A\ge2$,
$$
\max_x W_x/H\ge 1+1/p.
$$
This is [Feasible.short2](../../proofs/Growth/TorusFiveSlackAll.lean). At two input digits the strict loss beyond one full direction gives this by integrality. At larger widths remove any common extra digit of agreement. A nonconstant lowest digit has a repeated value. In a branch carrying that value one whole direction at level zero is lost, in addition to the loss inside the branch. A constant lowest digit with a branch gaining a digit also costs a full direction. Otherwise we may carry a bound up from a child.

There is a separate gain when the lowest digit is constant and in **every** branch the next digit varies. Plot the second digit against the first input digit, with multiplicity. There are two entries in different columns and at different heights with different multiplicities. At the heavier one, the line joining them has less mass outside its own column. The positive external contribution also rules out contributions within that column in the same direction. This yields an extra $1/p$ gap alongside a whole missing direction, both separate from the gaps two levels deeper. See [flat_charge](../../proofs/Growth/TorusFiveSlackFlat.lean).

At $p=3,A=2,N=5$ the lower bound improves to **$5/3$** by [Trio.nine](../../proofs/Growth/TorusFiveTrioNine.lean). In the case where every branch varies, each column has two equal entries and a third distinct one. The [first finite check](../../proofs/Growth/TorusFiveTrioProfile.lean) compares their two nonzero slopes. Either a repeated entry already has both necessary extra gaps, or two columns have a shared repeated value which is the singleton value in the third. For the latter case the [second check](../../proofs/Growth/TorusFiveTrioFive.lean) tests the next digits of the five matching entries. Some load among the four repeated entries differs modulo three. Contributions internal to a column are divisible by three, so the difference certifies another gap. Both checks use kernel reduction.

## At width 81

Assume $A=4,N=9$ and a constant lowest output digit. The budget is 81 in ordinary units. If all three branches vary in the next digit, the first finite check gives a repeated entry with two positive external counts totaling at most four. The lowest level costs at least 27, the next at least $2\cdot9=18$, and a graph of width nine inside that entry costs at least $9\cdot5=45$ at a suitable input. Their sum is 90, which is impossible. The same calculation works with just one positive external count of one. See [Trio.no_flat_uniform](../../proofs/Growth/TorusFiveTrioWall.lean) and [Trio.no_one](../../proofs/Growth/TorusFiveTrioOne.lean).

A constant branch forces the repeated value in each other branch to agree with it, by the [external load bound](../../proofs/Growth/TorusFiveTrioFixed.lean). If two branches vary, the singleton of one then gives an external count of one at the repeated entry in the other. Thus at most one branch varies. Within it at most one of three entries differs.

**Conclusion.** If the lowest digit of $z$ is constant then $z$ is constant modulo nine outside at most one input residue class modulo nine. This covers at least 72 inputs. See [Trio.residues](../../proofs/Growth/TorusFiveTrioOutlier.lean). The width 81 question is still open.

[Text license](../../paper/LICENSE.md) · [Code license](../../LICENSE)
