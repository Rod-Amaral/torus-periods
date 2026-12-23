# A half-capacity bound across five direction levels

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

**Update.** The [general direction theorem](every-direction.md) now covers all eligible levels and all primes with the original height test.

Write $L(p^a)=p^{h_a}$ for an odd prime $p$. Use the [compatible graph criterion](two-digit-threshold.md) and [direction counts](partial-directions.md). The graph consists of $(x,pz(x))$ on the $p^m$ by $p^n$ torus. Feasibility means compatibility and no collinear triple.

**Theorem.** Suppose $0\le d\le 5$, $m\ge d+2$, and the graph is feasible with
$$
n\le h_{m-d}+2d.
$$
For each nonzero direction $r$ modulo $p$ there is an input $x$ with
$$
2L_x(d,r)\ge p^{m-1}.
$$
The input may depend on $r$. A partner $y$ with $j=v_p(y-x)$ contributes $p^j$ to $L_x(d,r)$ when $z(y)-z(x)\equiv p^dr(y-x)\pmod {p^{j+d+1}}$. The capacity is $p^{m-1}$. See [halfFive](../../proofs/Geometry/TorusFiveArborLevelFive.lean).

An earlier [half-capacity bound](../../proofs/Factors/TorusFivePeakGap.lean) required that the outputs already agree modulo $p^d$. The new result makes no initial agreement assumption. It imposes the height bound above, which can be more restrictive than the earlier bound $h_m+d$.

## What this tells us

* If a feasible graph on $p^m$ inputs, $m\ge4$, saves a digit against the height exponent $h_{m-2}+5$, its level-two loads must reach half capacity in every nonzero direction. For $p\ne5$ the [two-digit construction](two-digit-threshold.md) attains $h_{m-2}+5$.
* At width $p^4$ the same conclusion holds at exponent nine for every odd prime.
* At width 729, the smaller candidate requires a graph at exponent 14. For each of the two nonzero directions, **some input has load at least 122 at level two**. Here $h_4=10$ and the capacity is 243. These are counts with weights.

[All three consequences](../../proofs/Geometry/TorusFiveArborLevelApply.lean) passed Lean checks. They give necessary tests. They do not determine the answer at 729.

## The proof

Fix $a=m-d\ge2$ and $r\ne0$. Suppose a counterexample has level $d$ load strictly below half at every input. Raise its exponent to $h_a+2d$, which preserves this strict bound. Use strong induction on $d$ for fixed $a,r$. When passing down one input digit, the internal contribution scales by $p$ and so does the capacity. Thus the strict bound passes to every restricted graph. Removing a common extra output digit from a quiet graph decreases the level of this strict bound by one. See [the two operations](../../proofs/Geometry/TorusFiveArborLevelThin.lean).

### What the induction forbids

At a node reached by restricting $b$ input digits, suppose we can remove $e$ further output digits with $b\le e\le d$ and $e>0$. We can also restrict another $e-b$ input digits. The resulting graph has $a+d-e$ input digits, height exponent $h_a+2(d-e)$, and the same strict bound at level $d-e$. This contradicts the induction hypothesis. See [Frame.reject](../../proofs/Geometry/TorusFiveArborLevelFrame.lean).

Here is a sufficient condition for removing $e=t+1+k$ output digits. The outputs have a common prefix of length $t$, and a nonzero direction at level $t$ is absent everywhere. At each of the next $k$ levels there is a nonzero direction with load strictly below capacity throughout that graph. The direction may differ from level to level. [Removing a prefix](../../proofs/Factors/TorusFiveFallSharp.lean) and [successive quiet divisions](../../proofs/Geometry/TorusFiveArborLevelThin.lean) then give the claimed reduction.

### Why the first changing digit cannot be early

Suppose the first varying digit of $z$ is at index $j<d$, numbered from zero. Call its value the color. At depth $b\le j$ it has local index $t=j-b$. We use the [earlier voting argument](../../proofs/Factors/TorusFiveVoteCombine.lean) with a new condition for retaining a color.

Retain a color present at this node if, at some level among $t+1,\ldots,t+b$, **every** nonzero direction is full somewhere on that color. Equivalently, it is impossible to find at each of these levels a nonzero direction strictly below capacity throughout the color class. At the root the list of levels is empty, so no color can be retained. We prove that every node where the color varies retains at least one, a contradiction.

* If the color is constant in each immediate child, choose two children of different colors. Each sees the other filling one direction at level $t$. In the child itself that direction is absent, and it has a common prefix of length $t$. If its color were not retained, we could remove $t+1+b=j+1$ output digits there. This is forbidden since we restricted only $b+1$ input digits. Thus two colors are retained. The case $t=0$ always has this form by compatibility.
* A color retained by a child passes up to the parent if another child has any point of a different color. That point consumes positive capacity throughout the chosen color, providing one additional level where a direction is strictly below capacity in the child. See [Needs.up and Frame.dual](../../proofs/Geometry/TorusFiveArborLevelNeeds.lean).
* The [combination lemma](../../proofs/Factors/TorusFiveVoteCombine.lean) also tracks the case of only one retained color. In that case a different color occupies a strict majority. For its application we must show that a majority in such a child agrees with any constant sibling. If they differ, the majority uses more than half of a direction at level $t$ in the constant sibling. The half-capacity dichotomy, applied there using the common prefix of length $t$, forces that direction to be absent internally. We can then remove $t+1$ digits at depth $b+1$. When $t=1$ the varying child would retain two colors, so we only need this argument for $t\ge2$. Since $b+t=j<d\le5$, this gives $b\le t$. The reduction is forbidden by the induction. This is [the step using five](../../proofs/Geometry/TorusFiveArborLevelAgree.lean).

[Inducting up through the nodes](../../proofs/Geometry/TorusFiveArborLevelInduce.lean) proves that no such $j$ exists. Thus $z$ agrees modulo $p^d$ throughout. The old half-capacity bound applies because $h_{a+d}\ge h_a+d$. This [finishes the proof](../../proofs/Geometry/TorusFiveArborLevelFive.lean).

The restriction $d\le5$ reflects the proof. At $d=6$ the counting argument allows $b=3,t=2$, where the reduction consumes four input digits and guarantees only three extra output digits. The [extension to all levels](half-all-levels.md) resolves this issue at $n\le2m+2$ and in several other cases.

The new modules passed targeted Lean checks and the main theorem reports only the three standard axioms. The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
