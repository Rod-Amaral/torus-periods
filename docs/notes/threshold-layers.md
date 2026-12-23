# How many layers do unequal thresholds require?

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

We can handle an arbitrary number of exceptional groups. Some may have no useful agreement beyond the compulsory digits. The theorem below gives the **exact** cost of separating the conflicts under a particular test. Obtaining one single projected cap, with or without that test, is a different question.

## The torus statement

Use the hypotheses on groups and the complementary projection from [mixed decomposition](mixed-decomposition.md). Start with a cap at width $rp^m$ and height $sp^n$, with $p$ prime to $rs$, and take $1\le a\le m$. Each group $i$ has a threshold $c_i\le D$. It covers the lifts of its column, and equal input digits through depth $j$ force agreement of the heights through depth $j+c_i+1$ for $a\le j<m$. Fix one representative $P_i=(X_i,Y_i)$ in each group.

Call a pair a conflict when, **for every** $0\le j<a$,
$$
p^j\mid X_i-X_l\quad\Longrightarrow\quad
p^{j+1+\max(c_i,c_l)}\mid Y_i-Y_l .
$$
On single-valued graphs $(x,pz(x))$ with distinct columns modulo $p^a$, this just says that the gain of the pair is at least both thresholds.

For any demands $w_i\ge0$, there are $k$ layers of the chosen representatives with each representative in exactly $w_i$ layers and every layer passing the pairwise separation test if and only if every pairwise conflicting set has total demand at most $k$. **Each layer is a cap at width $rp^a$ and height $sp^{a+D}$.** Each is separated at the common bound $D$. This is [plan_iff](../../proofs/Lifts/TorusFiveArborUltraPlan.lean). Neither the representative nor its coordinates need to change.

[The geometric relaxation](conflict-pairs.md) allows a further saving with unit demands. Assume separation at $D$, and suppose every conflicting pair satisfies the earlier geometric condition relative to every third point. In particular it suffices for the two columns in each conflicting pair to differ modulo $p$. If the largest pairwise conflicting set has size $w$, then exactly $\lceil w/2\rceil$ layers suffice under the rule forbidding any triangle of conflicts within a layer. Pair up the independent layers. Three mutually conflicting representatives cannot fit into two independent sets. Thus each combined layer passes the geometric test, which makes the projection safe. Conversely every layer under that rule holds at most two members of a clique. See [double_iff](../../proofs/Lifts/TorusFiveArborUltraPair.lean).

## The general coloring theorem

Take two symmetric nonnegative integer similarities $X,Y$ on an index set, each satisfying
$$
X(i,l)\ \ge\ \min(X(i,j),X(j,l)).
$$
The standard example is the number of common digits up to some maximum depth. There is no assumption that the two systems of nested groups agree. Join $u,v$ if
$$
X(u,v)+\max(c_u,c_v)\le Y(u,v).
$$
The resulting graph admits optimal coloring on every finite subset. [The digit version](../../proofs/Lifts/TorusFiveArborUltraTouch.lean) takes the first similarity from columns and the second from heights. The first is cut off at $a-1$ and the second at $a+D$. Add one to the thresholds to recover the [torus conflict rule](../../proofs/Lifts/TorusFiveArborUltraBad.lean).

A more general [two-term rule](../../proofs/Lifts/TorusFiveArborBothPath.lean) works in the same way. Choose any ordering with both $f_i$ and $g_i$ nondecreasing. Join a pair precisely if
$$
X(u,v)+\min(f_u,f_v)+\max(g_u,g_v)\le Y(u,v).
$$
This includes a minimum, a maximum, and a sum of the two individual costs. For arbitrary multiplicities in the Lean theorem we require the inequality also on equal entries. One can raise the diagonal of $Y$ if needed. The digit version already satisfies this condition.

### An optimal greedy algorithm

Process vertices in the specified order. Take $k$ available colors. A color blocks an unprocessed vertex if some earlier neighbor has that color. It blocks a set if it blocks all members, possibly through different neighbors. For every clique $T$ of unprocessed vertices maintain
$$
|T|+\#\{\text{colors blocking }T\}\le k.
$$
This holds initially if the largest clique has size at most $k$. The inequality for the singleton $\{v\}$ guarantees an available color at the next vertex $v$.

Among available colors that have already been used, take a color containing a vertex $u$ maximizing $Y(u,v)-f_u$. If all available colors are empty, choose any one of them. Two facts about the similarities make this work.

1. For an earlier nonneighbor $u$ of $v$ and a later neighbor $x$ of $v$, the pair $u,x$ is an edge exactly when $Y(u,v)-f_u\ge X(v,x)+g_x$. Consequently the chosen color already blocks every such $x$ blocked by any available color.
2. There is no induced path $u,y,x,v$ with $u$ earlier than $v$ and $x,y$ later than $v$. [The four-vertex calculation](../../proofs/Lifts/TorusFiveArborBothPath.lean) applies the two similarity inequalities to these vertices and uses the order of the costs. It also proves the first fact.

If the chosen color newly blocks a future clique $T$, pick $x\in T$ that it did not block before. This $x$ is adjacent to $v$. If some $y\in T$ is not adjacent to $v$, an earlier $u$ of the chosen color must have blocked $y$. This is precisely the forbidden path. Hence all of $T$ is adjacent to $v$. Any color already blocking $T$ also blocked $v$, by the first fact. The previous inequality for $T\cup\{v\}$ therefore gives the new inequality for $T$. This proves [the algorithm](../../proofs/Lifts/TorusFiveArborBothColor.lean). Trying increasing budgets or binary search recovers the optimum without first enumerating the cliques.

To handle demands, replace each vertex with its requested number of copies. Copies conflict with one another. Projecting each color back gives [the exact weighted theorem](../../proofs/Lifts/TorusFiveArborBothPerfect.lean).

## Comparing distances

There is a useful interpretation outside the torus. Let $A,B$ be integer distances on the same labels, each satisfying the four-point condition
$$
A(i,k)+A(j,r)\le\max(A(i,j)+A(k,r),A(i,r)+A(j,k))
$$
for every ordering. The graph joining labels when $B(i,j)\le A(i,j)$ has the same weighted coloring property. These hypotheses include the usual distances in two trees with integral edge lengths. No choice of tree representation enters [the Lean proof](../../proofs/Lifts/TorusFiveArborBothMetric.lean).

Indeed fix a reference label $r$. The quantities $A(i,r)+A(j,r)-A(i,j)$ and the corresponding ones for $B$ are similarities as above. Take the individual cost $B(i,r)+M-A(i,r)$ with $M$ at least the largest $A(i,r)$. Increase the second similarity by $2M$. The sum version is now exactly the distance comparison.

Arbitrary voting patterns in [the majority test](majority-lines.md) require more care. An experimental five-vertex example in the abstract model has a cycle of length five. This is not a claim about a cap exhibiting that pattern.

The [combined incremental audit](../../proofs/Lifts/TorusFiveArborUltraReview.lean) reported only the standard Lean axioms for the main results. These theorems alone do not decide whether a feasible graph always admits a single reusable layer.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
