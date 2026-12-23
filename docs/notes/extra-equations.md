# When a small number of extra equations permits an exact geometric test

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

For a [one-digit lift](last-digit.md), each remaining collinear triple forbids an affine equation in the new digits or is permanent. A forbidden equation is viewed as the set of assignments satisfying it. Repetitions count only once. This note gives a test at every odd prime, independent of the number of variables.

The broader question of covering finite spaces by hyperplanes is studied, for example, in [Hyperplane covers of finite spaces and applications](https://cs.bme.hu/~ppp/publications/Hyperplane_covers.pdf). The argument below uses elementary moves and irredundant covers. No priority claim is intended.

## A sharp test at the boundary

An equation is **exposed** in a family if a simultaneous change of digits can affect it while preserving every other equation in that family. Here affecting an equation means that moving in the chosen direction can change membership in its forbidden set. A family $B$ is independent if every member is exposed in $B$. For proper hyperplanes this is the usual independence of the normal vectors.

Take any family $F$ of the lift equations. Suppose there is an independent $B\subseteq F$ with at most $p-1$ extra equations. Include permanent conflicts among the extras.

* If the number of extras is at most $p-2$ and there is no permanent conflict, [a lift always exists](../../proofs/Lifts/TorusFiveArborSurplusSmall.lean).
* With at most $p-1$ extras, a lift fails [if and only if](../../proofs/Lifts/TorusFiveArborSurplusPattern.lean) there is a permanent conflict, a set of $p$ pairwise disjoint forbidden hyperplanes, or a pencil of $p+1$ forbidden hyperplanes.

A pencil consists of $p+1$ distinct hyperplanes meeting in one common subspace such that the intersection of any two is that same subspace. The test only needs incidence and intersections. In particular it need not try digit assignments. The bound $p-2$ for unconditional success cannot increase. The $p$ equations $x_i-x_j=c$, one per $c\in\mathbb F_p$, have one independent member and $p-1$ extras, and cover all assignments. A pencil has two independent members and $p-1$ extras.

For a small illustration at $p=3$, write $u=x_1-x_0$ and $v=x_2-x_0$. Forbid $u=0$, $v=0$, $u+v=0$ and $u-v=1$. Every change that affects any equation affects at least three, so the earlier removal test cannot start. There are two extras and no obstruction in the list above. Indeed $u=v=1$ works. Changing the final right hand side to zero gives a pencil and rules out all choices. This illustration concerns the affine equations in isolation.

## Why this works

Take a minimal subfamily $G$ covering every assignment. Every member has a private witness where only it is hit. A move affecting anything must affect at least $p$ members. Otherwise one could start at a private witness and avoid all affected equations by choosing one of $p$ amounts of the move. If exactly $p$ are affected and none of the unaffected equations is hit, the forbidden amounts are all distinct. A [collision](../../proofs/Lifts/TorusFiveArborSurplusTight.lean) would leave a free choice.

For an independent member belonging to $G$, its private move changes at most itself and the $p-1$ extras. Therefore all extras must belong to $G$ and be affected by this move. Suppose three independent members belong to $G$. Start at the private witness of the first. Keep it hit. Using the moves of the other two, arrange to hit one fixed extra while avoiding both of those independent members. For each amount of the first of these two moves the extra determines a unique amount of the second, and these amounts are all distinct. At most two of the $p$ choices fail, so this is possible for $p>2$. Now two of the forbidden amounts for the original private move coincide. The [contradiction](../../proofs/Lifts/TorusFiveArborSurplusTriple.lean) shows $|G|\le p+1$.

Without a permanent conflict at least $p$ hyperplanes are needed. At $p$ the same collision argument makes them disjoint. At $p+1$ some two intersect, or else a proper subfamily already covers. At an intersection of two, move within one while leaving the other. The $p$ remaining hyperplanes all respond to the move by minimality. If a third missed the intersection, move until it is hit. The second hyperplane is now missed, and a move preserving that second hyperplane would give a collision. Thus any two intersecting hyperplanes meet inside every member. See the [classification](../../proofs/Lifts/TorusFiveArborSurplusFan.lean) and [converse](../../proofs/Lifts/TorusFiveArborSurplusSweep.lean).

## Repeating the test

There is a [stronger removal rule](../../proofs/Lifts/TorusFiveArborSurplusCut.lean) for systems with arbitrarily many extras. First remove groups affected by one move touching between $1$ and $p-1$ equations until no such move exists. Now set aside at most $p-1$ equations. If that exposes three or more of the remaining equations, the set put aside may be discarded. To see this, every exposed move must affect the whole set put aside. A minimal cover containing any discarded equation would then also have to contain all three exposed ones, which is impossible by the collision argument. Both kinds of removal preserve every minimal cover. [Alternate them](../../proofs/Lifts/TorusFiveArborSurplusReduce.lean) and apply the geometric test when the remainder is small enough relative to its independent subfamily.

The [applications](../../proofs/Lifts/TorusFiveArborSurplusPeriod.lean) include an exact test under these hypotheses for ordinary lifts and for lifts with additional separation conditions. For $r$ coprime to $p$, certificates for the $p^a\tau(r,s)$ required points at every $s\mid P(r)$ imply $v_p(L(rp^a))\le b+1$. There is also a criterion at $729$ starting from the ten-digit agreement in [the earlier construction](last-digit.md). Neither the required lists nor the removals are guaranteed in general. In fact [arbitrarily large obstructions](graph-lifts.md) occur even for two prime factors.

All [53 named results](../../proofs/Lifts/TorusFiveArborSurplusReview.lean) passed targeted Lean checks and reported only standard axioms.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
