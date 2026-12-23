# Matching the input digits to direction levels

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Consider a compatible graph $(x,pz(x))$ on the $p^m$ by $p^n$ torus, with no three points on one line, where $p$ is prime and $1\le m\le n$. Index the input digits from zero. The order of a pair of different inputs is $J=v_p(y-x)$, the first digit where they differ. Fix a direction level $d$ with $0\le d<n-m$ and a nonzero residue $s\bmod p$. At an input $x$ the contribution **from order $J$ alone** is
$$
B_x(J,d,s)=p^J\#\{y:v_p(y-x)=J,\
 z(y)-z(x)\equiv p^d s(y-x)\pmod {p^{J+d+1}}\}.
$$
The sum over $J$ is the [ordinary load](every-direction.md), bounded by $H=p^{m-1}$.

## The matching theorem

Say that order $J$ supports level $d$ if there exists **one** class $u\bmod p^J$ with both properties below.

* All outputs in the class agree modulo $p^{J+d}$.
* For every $s\ne0$, some $x$ in this class has $2B_x(J,d,s)\ge H$. The choice of $x$ may depend on $s$.

At odd primes, **all $m$ input digits can be assigned distinct levels they support**. This applies at every feasible height. The assignment $J\mapsto g(J)$ can be chosen so that for $J<K$,
$$
g(J)+J=g(K)+K\quad\text{or}\quad g(J)<g(K).
$$
Thus the levels come in runs in descending order, each run beginning above all levels in the preceding runs. This is [the odd-prime theorem](../../proofs/Geometry/TorusFiveArborOrderAssign.lean).

At two the same result holds if we allow one possible extra label $n-m$. Only one of the last two input digits can have it. Its class then has all outputs equal modulo $2^{J+n-m}$, which gives the horizontal direction at the last available level when $n>m$. For a [block](repeat-directions.md) this exception cannot occur. See [allOrders and shortAssign](../../proofs/Geometry/TorusFiveArborOrderAll.lean).

At every prime, for any particular $0\le d\le m-2$ with $n\le h_{m-d}+2d$, some order supports $d$. Here $L(p^j)=p^{h_j}$. This [individual conclusion](../../proofs/Geometry/TorusFiveArborOrderEvery.lean) need not use the same assignment as the simultaneous count. The previous [count of levels](peak-levels.md) and [bound at a given level](every-direction.md) allowed the load to come from many orders and the anchors for different directions to come from unrelated classes.

## Why the matching exists

Let $t$ be the first varying digit of $z$. Look at the first input digit. For each nonzero direction $s$, the load from other first-digit classes at level $t$ reaches at least half the capacity somewhere. Indeed, if it stayed below half, [the half-capacity calculation](../../proofs/Factors/TorusFivePeakThin.lean) forces the varying digit to be fixed in each first-digit class. Plot these fixed colors against the first input digit. No nonhorizontal line can contain three of them since that would exceed capacity. The [finite-field slope theorem](../../TorusPencilSlopes.lean) gives a pair in direction $s$, providing a whole first-digit class as partners. See [halfHead](../../proofs/Geometry/TorusFiveArborOrderHead.lean).

Let $b+1$ be the least number of input digits determining this first varying digit. Compatibility gives $b\le t$. For each $J\le b$, some class modulo $p^J$ still sees variation. Restrict to it and divide both coordinate differences by $p^J$. The first varying output position is now $t-J$. By the preceding paragraph all directions there reach half capacity using partners in different first-digit classes in these reduced coordinates. Restoring the digits multiplies the weights and capacity by the same factor. This supplies [the first run](../../proofs/Geometry/TorusFiveArborOrderBand.lean) of assignments, $g(J)=t-J$ for $0\le J\le b$.

If input digits remain, the [first variation lemma](../../proofs/Geometry/TorusFiveArborLevelFirstPocket.lean) supplies a class after $b+1$ restrictions in which we can divide out $t+1$ extra digits. This class can differ from the classes witnessing the first run. Recurse there. Restoring the graph adds $t+1$ to the levels and $b+1$ to the orders, so collisions with the first run are impossible. See [the transport of class and load](../../proofs/Geometry/TorusFiveArborOrderSlice.lean).

If the first $n-m$ output digits are constant, each of the $p-1$ other first-digit classes already uses the whole horizontal capacity at the top. This excludes the case at odd primes. At two, each child therefore has the zero direction absent internally at the top. [The resulting bound](../../proofs/Geometry/TorusFiveArborOrderLimit.lean) forces $m\le2$. This gives the [binary endpoint](../../proofs/Geometry/TorusFiveArborOrderLate.lean).

## What failure at a particular level would imply

If no single order supports $d$, and all outputs agree through $d$ digits, then they agree through $d+1$ digits by the first step of the matching argument. Apply this reasoning in each child, since a supporting order there would also work in the parent. Thus the whole graph gains $d+1$ digits of agreement on every pair. See [the proof](../../proofs/Geometry/TorusFiveArborOrderMiss.lean).

If the outputs vary earlier, use the [first variation lemma](every-direction.md) to reduce until the common-prefix argument applies. The [reduction](../../proofs/Geometry/TorusFiveArborOrderStrip.lean) for $d<m$ at an odd prime fixes $d$ input digits and removes $2d+1$ output digits. Hence $h_{m-d}+2d+1\le n$ if $m-d\ge2$. The [joint bound](../../proofs/Geometry/TorusFiveArborOrderBudget.lean) also holds when marking unsupported levels and then extending a run of marks whenever the next level fails to reach full capacity in some nonzero direction. With $S$ the marks and $D=\max S<n-m$, put $k=D+1-|S|$. For $k<m$ the height must satisfy
$$h_{m-k}+D+1+k\le n$$
at odd primes.

## A bound for every class

At odd primes, **every** class $u\bmod p^J$ with $J<m$ has a supporting level. Take the first varying digit after fixing those inputs and removing $J$ digits of each coordinate. This is [nodeExists](../../proofs/Geometry/TorusFiveArborOrderNodes.lean). Write $E_u(J,d,s)$ for the total contribution from orders less than $J$. This total is the same at every input in the class, because its outputs agree through $J+d$ digits. For the level just found,
$$
2E_u(J,d,s)+p^{\max(J,m-1-d)}\le H
\quad (s\ne0).
$$
Indeed, the load from order $J$ is a multiple of $p^J$ and also of $p^{m-1-d}$ when $d<m$. For the latter, membership of a partner depends only on its first $J+d+1$ input digits, so each qualifying prefix contributes $p^{m-1-d}$ if that many input digits are available. See [the divisibility calculation](../../proofs/Geometry/TorusFiveArborOrderRound.lean). Rounding half the capacity up to the next multiple gives the [exterior bound](../../proofs/Geometry/TorusFiveArborOrderBound.lean).

At $J=m-1$ the class has only $p$ inputs. It fills the entire capacity in every nonzero direction at its level, and the exterior contribution is zero. Thus for **each** $u<p^{m-1}$ there is a $d<n-m$ such that
$$
v_p(z(y)-z(u))\ne v_p(y-u)+d\quad\text{whenever }y\not\equiv u\bmod p^{m-1}.
$$
See [the exclusion](../../proofs/Geometry/TorusFiveArborOrderClear.lean) and [the theorem for all classes](../../proofs/Geometry/TorusFiveArborOrderClasses.lean).

## Width 729

For the proposed smaller period $3^{14}$ at width $3^6$, all six orders must support different levels among $0,\ldots,7$. At each of the 243 classes of three inputs, at least one level has the exclusion above for all 726 outsiders. The level may vary from class to class.

Levels zero through two each have a supporting order. At most one of the first six levels can lack one. If level three lacks one, a complete optimal graph on 27 inputs occurs in one class modulo 27. These [Lean results](../../proofs/Geometry/TorusFiveArborOrder729.lean) are necessary conditions. The [choice of period](ternary-six.md) remains open.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
