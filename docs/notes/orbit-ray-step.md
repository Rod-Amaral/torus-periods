# A linear separation bound independent of the number of digits

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This note continues [the conic argument](orbit-ray-env.md). No priority claim is intended. This improves the common-label reduction for mixed widths. It does not settle the arithmetic least-period problem for all widths.

## Statement

Let $m,n>0$, $p$ prime, $p\nmid mn$, $t=p+1$, and $d\ge0$. If
$$
p\ge129(d+8m)+257,\qquad \tau(mp,np)\ge mt-d,
$$
then at least $t-d$ common labels are possible in all $m$ columns, in the sense of the project's colored packing theorem. In fact [every such cap projects to one conic](../../proofs/Orbit/TorusFiveArborOrbitRayLinearLabels.lean), with at least $t-d$ labels occurring in all columns. This replaces the [iterated size condition](ahead.md) by a bound linear in $m+d$. No condition on the size of $n$ is needed.

The stronger version requires $p\ge129d+257$ and, for each prime power $Q=q^{v_q(m)}$ with $q\mid m$, either
$$
(2Q+1)(d+8Q)+4Q\le p\quad\text{or}\quad 129(d+8Q)+257\le p.
$$
This suffices since the argument runs separately on each primary part.

## Why the number of height digits drops out

Fix a component of width $Q=q^a$ and height $q^k$. Each column in this component projects to a plane arc of size at least $t-d$. Enclose each in a maximal conic. Two [different conics share at most four points](../../proofs/Orbit/TorusFiveArborOrbitRayCurves.lean), by evaluating the quadratic defining one in the other's coordinates. This is a polynomial of degree at most four after clearing denominators.

Suppose the $Q$ columns use $h>1$ distinct conics. Choose a conic $S$ used by as few columns as possible, say $r$ columns. Then $rh\le Q$. Discard every point whose projection lies both on $S$ and on some other conic used by a column. Each column assigned $S$ loses at most $4(h-1)$ points, and each other column loses at most four. The [total discarded](../../proofs/Orbit/TorusFiveArborOrbitRayDiscard.lean) is therefore at most $8Q$. Call the remaining set $V$. Both points projecting to $S$ and points projecting outside $S$ remain.

If heights on $V$ agree modulo $q^b$, partition $V$ by the value
$$x-c\lfloor y/q^b\rfloor\bmod Q$$
for any slope $c$ modulo $Q$. Each section projects injectively to an arc of size at least $t-L$, where $L=d+8Q$. Its plane points lie in the union of the original conics. In fact [all lie on a single one](../../proofs/Orbit/TorusFiveArborOrbitRayCapture.lean).

* Under the first inequality above, if the section were not contained in any one conic then each would contribute at most $2L+4$ points by the existing overlap estimate. Their union is too small.
* Under the second inequality, apply the new linear conic criterion to this section too. It would have at most four points on each original conic unless it agreed with one of them.

Thus no section can contain a retained point on $S$ and a retained point outside $S$. A pair with different next height digits would share a section for some slope, since that digit difference is a unit modulo $Q$. All pairs across the two classes must have equal digits, and both classes are present. Hence [the entire retained set agrees at the next digit](../../proofs/Orbit/TorusFiveArborOrbitRayFixedAtlas.lean).

Iterate on the **same** $V$ to $b=k$. All of $V$ then lies in one horizontal line in this component, so $|V|\le t$ despite $|V|\ge Qt-L>t$. This [contradiction](../../proofs/Orbit/TorusFiveArborOrbitRayPrimary.lean) forces a single conic for these columns. The existing propagation by coprime components [extends the conclusion to all columns](../../proofs/Orbit/TorusFiveArborOrbitRayPropagate.lean). The initial discards are used only in the contradiction argument and cost no labels in the conclusion.

## Least-period consequences

For $m=6$, $Q$ is 2 or 3, so $p\ge129d+257$ suffices by itself. The [previous criterion](orbit-ray-env.md) for $L(6p)=18ARp^2$ now holds with this condition [in place of $p\ge273d+414$](../../proofs/Orbit/TorusFiveArborOrbitRayLinearLeast.lean). For example [Lean verifies](../../proofs/Orbit/TorusFiveArborOrbitRayWider.lean) $p=19709$, $d=78$, and
$$L(118254)=4\,509\,650\,773\,941\,092\,352.$$

For general primary widths $q^a$, [the jump and mixing theorems](../../proofs/Orbit/TorusFiveArborOrbitRayDirectMix.lean) use $129(d+8q^a)+257\le p$ in place of the previous lookahead and conic cutoff. In particular any cap within $d$ of $q^a(p+1)$ on the $q^ap$ by $q^kp$ torus then implies
$$k\ge v_q(L(q^a))+\lceil\log_q(p+1-d)\rceil-1.$$

The [targeted axiom audit](../../checks/targeted/orbit-ray-step-axioms.txt) covers 41 named results in 15 incrementally checked Lean modules. It reports only standard Lean axioms.
