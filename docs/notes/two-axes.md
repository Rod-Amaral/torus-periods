# Exactly which widths always split into layers?

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

For a positive integer $m$, let $\omega(m)$ count its **distinct** prime divisors. A cap on the $m$ by $n$ torus has no three points on a wraparound line. A full cap has $2m$ points. A sheet meets every tilted column $X=tY+c\bmod m$ exactly once, for all integers $t,c$. This includes the ordinary columns. By the [counting theorem](nonlinear-projections.md), a sheet also meets every selection $X=u(Y)\bmod m$ exactly once if $u$ respects congruences modulo every divisor of $m$.

**Theorem.** Every full cap of width $m$ at every positive height splits into two sheets if and only if $\omega(m)\le 2$. The [formal statement](../../proofs/Lifts/TorusFiveArborDoubleLaw.lean) is `Torus.Projection.Box.Cycle.Pattern.classification`. The two sheets each have $m$ points. No uniqueness is claimed here.

The stronger property that every finite indexed collection meeting each tilted column exactly $k$ times splits into $k$ sheets, for all $k\ge 0$, has precisely the same criterion. This allows repeated points and requires no cap hypothesis. See `all_layers` in the same file.

**Prior work on lists.** Short and Barrett’s two-system argument specializes to two distinct primes. The circular channels of Baumeler, Feix and Wolf give a three-factor obstruction at the level of counts. The [comparison and direct proofs](../counting-precedents.md) explain what carries over. To prove the torus classification we also need the congruence restrictions at prime powers and a geometric construction that avoids every collinear triple.

For $\omega(m)\ge3$ the counterexample exists at height $m^{7+h}$ for **any** integer $h\ge0$ with $2^h\ge m$. This is an existence bound. The [unique split at simultaneous minima](two-sheets.md) remains valid at any width under its height hypothesis. The classification does not decide the least period or the first height at which a full cap exists.

## The smallest width admitting a failure

[Here are 60 points](../../proofs/Lifts/TorusFiveArborDoubleThirty.lean) on the $30$ by $202\,500$ torus. The [Lean check](../../proofs/Lifts/TorusFiveArborDoubleScan.lean) certifies all $\binom{60}{3}=34\,220$ unordered triples using the [determinant divisibility condition](../../proofs/Geometry/TorusFiveArborPivotDet.lean). Forcing opposite colors along the following five pairs makes a split impossible. Read each row as pairing its point with the next, wrapping around at the end.

| Point index | $(X,Y)$ | Tilted column shared with the next point, modulo 30 |
| --- | --- | --- |
| 0 | $(0,49530)$ | $X=0$ |
| 1 | $(0,90756)$ | $X=24Y+6$ |
| 30 | $(6,161275)$ | $X=2Y+16$ |
| 4 | $(16,135630)$ | $X=5Y+16$ |
| 48 | $(21,59401)$ | $X=21Y$ |

Any sheet inside a full cap would have a complementary sheet by subtraction. Thus [the odd cycle](../../proofs/Lifts/TorusFiveArborDoubleCycle.lean) even rules out a single sheet inside this [particular cap](../../proofs/Lifts/TorusFiveArborDoubleFail.lean). The search used integer programming for a small incidence pattern and Boolean satisfiability to choose further height digits. Neither solver is needed by Lean. The check proves no minimality in the height.

## Splitting with two prime powers

Write $m=p^a q^b$ with coprime factors. Zero exponents are allowed. The Chinese remainder theorem lets us choose a congruence-preserving rule on each factor independently. Call the two choices $u,v$. A full cap gives exactly two hits for every choice by [the tilted-column count](../../proofs/Geometry/TorusFiveArborBoxMinimum.lean) and [its extension](../../proofs/Geometry/TorusFiveArborTiltEvery.lean).

To extract a single sheet it suffices to assume that the number of hits is always positive and is independent of **one** choice with the other fixed. Suppose this is $u$. The following argument works with arbitrary finite collections.

* Split the points by their first height digit on the first factor. Changing $u$ on just one such digit preserves compatibility. Thus the count in each piece is also independent of $u$. If one piece stays positive for all choices, retain it.
* Otherwise each piece has some $v_0$ where it vanishes for every $u$. Patching $v$ into $v_0$ on only one height digit of the second factor shows that the contribution of this smaller piece is independent of $u$. Sum over the first digits. Every piece cut by the second digit system now has count independent of $u$. Fix $u$ and minimize over $v$. An occupied second-factor piece must stay positive as $v$ varies, since a local change to zero would reduce the minimum. Its independence of $u$ makes it positive everywhere. See [the patch argument](../../proofs/Lifts/TorusFiveArborDoubleCross.lean) and [the minimum argument](../../proofs/Lifts/TorusFiveArborDoubleSplit.lean).
* On the retained piece the first height digit of one factor is fixed. For every possible first column digit on that factor, restrict to it and [remove one digit from both coordinates](../../proofs/Lifts/TorusFiveArborDoubleDescend.lean). The weaker induction hypotheses persist. Extract a single sheet for each of these smaller problems. [Unite the selections](../../proofs/Lifts/TorusFiveArborDoubleJoin.lean). A rule on the original piece uses exactly one first column digit, hence hits exactly once. A depth-zero factor has no choices that change the count, and with both depths zero one point suffices.

This [induction](../../proofs/Lifts/TorusFiveArborDoubleWin.lean) lowers the sum of the two exponents. [Applying it to tilted columns](../../proofs/Lifts/TorusFiveArborDoubleSelect.lean) extracts one sheet. [Subtracting it repeatedly](../../proofs/Lifts/TorusFiveArborDoubleSheet.lean) splits an exact $k$-fold collection.

## An obstruction at three coprime factors

Write $m=rst$ with $r,s,t>1$ pairwise coprime, possible [exactly on the other side of the prime-count threshold](../../proofs/Lifts/TorusFiveArborDoubleFactors.lean). Use two indices per column. A column is a triple of residues modulo $r,s,t$. In each factor record a zero bit if its residue is zero and a one otherwise. These three bits and the choice of index specify one of [16 types](../../proofs/Lifts/TorusFiveArborDoubleTable.lean).

For a factor $b$ among $r,s,t$ write the height in base $b$, using only digits zero and one. If three heights first differ at digit $j$, two digits agree and the third differs by a unit. Collinearity forces the two matching points to have identical columns modulo $b$. Indeed the first height difference is divisible by $b^{j+1}$ and the other is $\pm b^j$ modulo $b^{j+1}$. The determinant condition then gives the assertion after cancellation. [This argument](../../proofs/Lifts/TorusFiveArborDoubleFork.lean) allows composite $b$.

From least to most significant, [use the following digits](../../proofs/Lifts/TorusFiveArborDoubleCode.lean).

1. Three bits prescribed by the table for each factor. For any three different types there is a factor where the two matching points at the first difference have different column bits.
2. Four bits identifying the type, the same in all factors. When two types agree and the third differs, in each factor the matching pair stays together until the other separates. Since the matching points have different columns somewhere, this excludes collinearity.
3. $h$ bits identifying the column, again the same in all factors. When all types agree, all three columns differ. At the first bit where they differ, the two still matching have different columns somewhere.

This excludes [every possible triple](../../proofs/Lifts/TorusFiveArborDoubleAvoid.lean). [Combine the local coordinates](../../proofs/Lifts/TorusFiveArborDoubleLift.lean) by the Chinese remainder theorem. To obstruct splitting, choose actual column residues zero and one to match the bits in types $0,1,10,3,14$. For successive types, including the last and first, either the two columns agree in each given factor or the first height digits differ there. In either case a tilted column contains them in that factor. Combine slopes and intercepts across factors to obtain [a five-cycle in the full cap](../../proofs/Lifts/TorusFiveArborDoublePattern.lean).

## How many primes can have unrestricted heights?

The [earlier result](../../proofs/Geometry/TorusFiveArborBoxFree.lean) gives a split if all but one prime are at their own minimum full heights and the remaining constrained width is greater than one. There is a sharp distinction once two or more primes are allowed to vary.

* If $2^a$ exactly divides $m$, $a>0$, and $v_2(n)=2a-1$, the even and odd rows are the two sheets of every full cap. All other height exponents are unrestricted. More generally, suppose that a width prime is at its own minimum full height and the cap uses at most two height residues at that prime. Its residue classes give the sheets. [The proof](../../proofs/Lifts/TorusFiveArborDoubleEven.lean) uses separation at that prime alone. Every tilted column picks two points with different residues.
* For every $m=3rs$ with $3,r,s$ pairwise coprime and $r,s>1$, there exists a full cap with no sheet even with $v_3(n)=2$. In particular, take $r,s$ to be powers of two distinct primes other than 3. This disproves the unrestricted extension from one to two exceptions while keeping a third prime at its individual minimum. The example uses $n=9(rs)^{9+h}$ for any $2^h\ge m$. See [both formal statements](../../proofs/Lifts/TorusFiveArborDoubleBorder.lean).

The second construction keeps the coordinates at 3 on a $3$ by $9$ torus. It uses [24 types](../../proofs/Lifts/TorusFiveArborDoubleAnchor.lean) given by the index bit, the actual ternary column, and one column bit on each of $r,s$. For each type with ternary column $x$, use a prescribed $c\in\{0,1,2\}$ and take ternary height $c+3x^2$. For the other two factors use four prescribed height digits, five bits encoding the type and $h$ bits encoding the column. For three distinct types, the table checks that either the $3$ by $9$ component already excludes a line or one of the two remaining components does so by the first differing digit. Distinct points of the same type must differ in at least one of the latter components, giving [the repeated-type argument](../../proofs/Lifts/TorusFiveArborDoubleBlock.lean). [The five types](../../proofs/Lifts/TorusFiveArborDoubleExceptions.lean) $0,1,8,3,13$ give the odd cycle.

The proofs passed targeted Lean checks. The final theorems report only the three standard axioms.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
