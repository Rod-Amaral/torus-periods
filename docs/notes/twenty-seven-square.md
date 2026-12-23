# A four-direction count on the 27 by 27 torus

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

[OEIS A400437](https://oeis.org/A400437) already records the lower bound 20. The [comparison with projective examples](../literature.md#squares-rectangles-and-different-geometries) explains why a 21-point projective arc would need further work.

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

[Lean's upper bound](../../proofs/Lifts/TorusFiveArborPlateFinish.lean) is $\tau(27,27)\le21$. It includes arbitrary sets, with repeated rows and repeated columns allowed. This strengthens the [missing line theorem](ternary-squares.md) at this size.

[An explicit 20-point example](../../proofs/Lifts/TorusFiveArborPlateTwenty.lean) gives $20\le\tau(27,27)\le21$. The coordinates came from a [local search](../../experiments/square-local.cpp) with arguments `27 20 927 3000000 0`. Lean checked the 1,140 triples by kernel reduction. The example has repeated columns, so it supplies no lower bound for a graph meeting each column at most once.

For a proposed height exponent 14 at width 729, restrict the graph $(u,3z(u))$ to any class $u=x\bmod 27$. At most 21 of the 27 values can agree with any chosen $Y\bmod 3^{10}$. More generally, [the section theorem](../../proofs/Lifts/TorusFiveArborPlateSection.lean) applies on every $27a$ by $27b$ torus to a fixed residue of the first coordinate modulo $a$ and second coordinate modulo $b$. It also allows a shear by $t$ in the first coordinate when $a\mid t$. Removing these common digits gives a cap on the smaller square.

## Proof of the upper bound

Suppose there are $N\ge22$ points. Reduce the two coordinates modulo three, obtaining nine cells. Fix a point $i$ in a largest cell, of size $a$. The four lines through this cell in the small plane partition the other eight cells into four pairs. Let $e_d$ count the points of the pair in direction $d$, so $\sum_d e_d=N-a$ and $e_d\le2a$.

[Look along one direction](../../proofs/Lifts/TorusFiveArborPlateView.lean). Write $F=X$ and $G=\lfloor(Y-dX)/3\rfloor$, or $F=Y$ and $G=\lfloor X/3\rfloor$ in the vertical case. On the three cells in this line the remainder removed in defining $G$ is constant. A graph line $G=tF+c\bmod9$ lifts to a line of the original torus. Thus the nine choices of $t$ through $i$ have room for at most one partner each.

Each outside point of the pair costs one slope. Let $w_d$ be the sum of the costs of other points in the largest cell. Their costs are 0, 3 or 9. In particular

$$e_d+w_d\le9,\qquad 3\mid w_d,\qquad
\sum_d w_d\ge3(a-1)+6s,$$

where $s$ counts other points in the cell that agree with $i$ in both coordinates modulo nine. Indeed, each partner has a direction costing at least three, and [each such deep agreement costs nine](../../proofs/Lifts/TorusFiveArborPlateRooms.lean) in some direction. Hence $N+2a+6s\le39$. This argument works in any cell, so no three points can coincide modulo nine.

### Two refinements

* If two points of the largest cell have equal $G\bmod3$ and distinct $F\bmod9$, then $e_d\le4$. [Such a pair](../../proofs/Lifts/TorusFiveArborPlatePair.lean) excludes a whole residue of the slope modulo three for outside points. If $e_d\ge5$, each outside cell would have at least four points in the other two cells by maximality. [This limits each tag](../../proofs/Lifts/TorusFiveArborPlateRare.lean) $G\bmod3$ there to two points. Three with the same tag would either coincide modulo nine or one of them would need six slopes for the other two. In either remaining slope residue, when both outside cells contribute, [the three-group bound at one digit](../../proofs/Lifts/TorusFiveArborPlateSparse.lean) also limits their total contribution to two. Thus $e_d\ge5$ forces $w_d=0$.
* For $3\le a\le5$ we have $e_d\le7$. If both outside cells are nonempty, this is the [two-digit three-group inequality](../../proofs/Lifts/TorusFiveArborPlateSeven.lean). The alternative of one empty cell is immediate.

### The contradiction

Some $e_d$ is at least five. Otherwise $w_d+3e_d\le15$ for each direction by integrality. The sum would be at most 60 but at least $3N-3\ge63$.

If the largest cell has two points agreeing modulo nine, take one for $i$. Then $a\le5$. In some direction $e_d=0$ and $w_d=9$. Hence $22\le a+3\cdot2a$ gives $a\ge4$. For each of the other directions, $5w_d+9e_d\le63$ by the two refinements. Adding gives

$$234\ge\sum_d(5w_d+9e_d)\ge5(3a+3)+9(22-a)=213+6a\ge237.$$

Therefore all points of this cell are distinct modulo nine. In the direction with $e_d\ge5$, the first refinement forces distinct tags for the cell, so [its size is exactly three](../../proofs/Lifts/TorusFiveArborPlateThree.lean).

Every direction now has $e_d>0$ since three directions alone could account for at most 18 outside points. The three pairs within the cell must give three different directions. Otherwise all three points have the same tag in one direction, and [the three pairs exclude all slope residues](../../proofs/Lifts/TorusFiveArborPlateTriangle.lean) for outside points. In each of the three different directions $e_d\le4$. The last direction allows at most six. Thus $N\le3+3\cdot4+6=21$, as required.

[Targeted Lean checks](../../proofs/Lifts/TorusFiveArborPlateReview.lean) report only standard axioms. No search over point sets enters the upper bound.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
