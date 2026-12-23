# Locating the first changing ternary digit

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Consider a compatible graph $(x,3z(x))$ on the $3^A$ by $3^{2A+1}$ torus with no collinear triple. Such a graph would be necessary and sufficient for the least period to equal the lower bound when $A\ge2$.

**Theorem.** Suppose $z$ is constant modulo $3^D$. The following lower bounds on the fraction agreeing modulo $3^{D+1}$ hold.

| Conditions | Fraction | Location of possible exceptions |
| --- | --- | --- |
| $D\ge1,\ A\ge D+3$ | $8/9$ | In each class modulo $3^{D-1}$, at most one class modulo $3^{D+1}$ |
| $D\ge2,\ A\ge D+4$ | $26/27$ | In each class modulo $3^{D-2}$, at most one class modulo $3^{D+1}$ |

One residue works throughout the grid. In particular at width 729 and height $3^{13}$ the [two fixed trits](two-trits.md) give $D=2$. Then at least **702 of 729** outputs $z$ agree modulo 27, and all possible exceptions have the same input residue modulo 27. This leaves the existence question open.

See [shade](../../proofs/Growth/TorusFiveShadeTree.lean), [first_sparse](../../proofs/Growth/TorusFiveShadeAll.lean), [trim](../../proofs/Growth/TorusFivePinTree.lean) and [the final statements](../../proofs/Growth/TorusFivePinAll.lean). Digit numbering starts at zero.

## Matching majorities by projecting onto a line

An output color records digit $D$. Restrict one input digit and remove one output digit. This reduces $D$ by one. The load inequality using levels 0 and 1 and all later gaps passes to the restriction when $D\ge2$, since the two early levels receive no charge from outside. This allows the [single-exception argument](../../proofs/Growth/TorusFiveShadeSparse.lean) at the bottom of the tree. We still have to show that common colors in different parts of the tree agree.

The following [matching argument](../../proofs/Growth/TorusFiveShadeNear.lean) works over any odd prime field. Suppose one input branch has color $B$ on a fraction at least $1-1/(2p)$. In another branch consider a color $C$ which forms a strict majority in each child, with the same condition continuing down some path until a whole branch is colored $C$. If $B\ne C$, every point of color $C$ receives an external charge of at least $1-1/(2p)$ of the capacity in the same nonzero direction. Inside that branch at most $1/(2p)$ remains.

Consider the points of color $C$ in each row indexed by the next input digit. Project the next output digit along that direction, by subtracting the slope times the input digit. In each row some projected value occurs on more than $1/(2p)$ of that row. No such value can occur in any other row among points of color $C$, by the capacity bound. There are exactly $p$ rows and $p$ values. Thus all points of color $C$ in any one row have the same projected value. This supplies one more digit of agreement and allows us to continue down the path. On reaching the fully colored branch this contradicts the half-capacity bound for a live graph with this many shared digits. See [the projection](../../proofs/Growth/TorusFiveShadeCells.lean) and [the descent](../../proofs/Growth/TorusFiveShadeForce.lean).

## Why exceptions cannot coexist in two neighboring groups

Take the last three input digits involved, after fixing $D-2$ digits. Call the resulting graph the parent. Its first two output digits agree. Each of the parent's three children has at most one exceptional class out of nine. Suppose the first child has one. In the row containing this exception, take one of the two repeated entries. Restrict to the entry and remove one further common output digit. The resulting graph is live and at width $3^m$ has at least $m-2$ constant digits. Its first two levels correspond to levels 1 and 2 of the parent. Within the first child there are [no additional charges at these levels](../../proofs/Growth/TorusFivePinDuo.lean).

One direction at level 0 of the parent is missing. In the [budget](../../proofs/Growth/TorusFivePinInvoice.lean) for the next two levels, outside contributions to level 2 can total at most $2/9$ of the capacity, because only exceptions in the other children contribute. Write $E$ for the sum of the four early loads in the smaller graph, $H$ for its capacity and $G$ for any gap at a later level. In normalized units the [remaining inequality](../../proofs/Growth/TorusFivePinWeak.lean) gives
$$
(E-G)/H \ge 2-2/9 >5/3 .
$$

Under this strict inequality each nonzero direction at level 1 must be filled somewhere. Otherwise the direction stays below capacity after any further input restriction. The [width-27 argument](../../proofs/Growth/TorusFivePinThree.lean) forces a second fixed digit, so the inequality also survives restriction. At width nine integrality restores the full inequality $E-G\ge2H$. The [three-column test](../../proofs/Growth/TorusFiveDepthTight.lean) requires all three colors, while the partially occupied direction allows at most two. This proves [Weak.unpin](../../proofs/Growth/TorusFivePinDown.lean).

Even one exception in another child would contribute to the same level-2 direction at every point of the chosen repeated entry. That would keep the corresponding direction in the smaller graph strictly below capacity everywhere. Thus [both other children are constant](../../proofs/Growth/TorusFivePinWall.lean), leaving only one possible exception in 27.

Lean code is licensed under MIT. Notes are licensed under CC BY 4.0.
