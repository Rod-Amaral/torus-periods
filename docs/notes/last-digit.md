# The final height digit gives linear equations at every width

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $p$ be any prime. Fix width $rp^a$ and height $sp^b$ with $p\nmid rs$. Given any indexed list of points $(X_i,Y_i)$, we want to lift the heights to $sp^{b+1}$, preserving their old residues and the columns. The original points may repeat and may contain collinear triples.

**Every triple already on a line either stays on a line for every choice, or forbids exactly one affine equation in the new digits.** Every other triple remains safe. Thus a lift to a cap exists precisely when the forbidden sets fail to cover the digit space. This [equivalence](../../proofs/Geometry/TorusFiveArborRepairPeriod.lean) works with arbitrary $a,b\ge0$, with no relation between them.

## The equation

Choose $x_i\in\mathbb F_p$ and use height $Y_i+p^b x_i$ modulo $p^{b+1}$, retaining $Y_i$ modulo $s$. These two residues [specify the actual lift](../../proofs/Geometry/TorusFiveArborRepairLift.lean). A triple only matters if it is collinear on both the $r$ by $s$ factor and the original $p^a$ by $p^b$ factor.

If all three columns agree modulo $p^a$, the triple stays collinear. Otherwise call the three points $A,B,C$, ordered so that $e=v_p(X_B-X_A)<a$ and $p^e\mid X_C-X_A$. Take an integer $W$ satisfying
$$
X_C-X_A\equiv W(X_B-X_A)\pmod {p^a}.
$$
Put $U=Y_B-Y_A$ and $V=Y_C-Y_A$. Check
$$
p^{b+1+e}\mid p^a U.
$$

* If divisibility fails, the triple persists for every choice. In fact, for the fixed heights its line [lifts to every greater exponent](../../proofs/Geometry/TorusFiveArborRepairStep.lean). The divisibility test itself is invariant under the new digit choices.
* If divisibility holds, $p^b\mid WU-V$. The forbidden equation over $\mathbb F_p$ is
$$
x_C-x_A-W(x_B-x_A)=\frac{WU-V}{p^b}\pmod p.
$$
This is the [linear lifting theorem](../../proofs/Geometry/TorusFiveArborRepairLinear.lean). It allows $W$ to be a multiple of $p$. At least two coefficients are nonzero.

To see why the test works, write the two differences as multiples of one direction. Subtract $W$ times the first multiple from the second. Its horizontal component vanishes modulo $p^a$. [Cancellation using the exact order $e$](../../proofs/Geometry/TorusFiveArborRepairOrder.lean) makes its vertical component vanish through digit count $t$ whenever $t$ is at most the available precision and $p^{t+e}\mid p^a U$. This gives the equation at $t=b+1$. Conversely the equation itself gives a line using multipliers $1,W$. When divisibility fails, the multiplier can be adjusted without changing its horizontal effect to absorb the final digit. The [calculation of the carry](../../proofs/Geometry/TorusFiveArborRepairDigit.lean) is over the integers before passing to the field.

## Removing equations by changing several digits together

Identify duplicate forbidden sets. Given a vector $v$ of digit changes, an equation is affected if its linear part is nonzero on $v$. Starting with any assignment $x$, consider $x+tv$ for $t\in\mathbb F_p$. Every affected equation rules out [exactly one value of $t$](../../proofs/Geometry/TorusFiveArborRepairVector.lean).

If a vector affects between one and $p-1$ remaining equations, remove them together. Any solution of the rest extends to one avoiding the removed equations by moving in that direction. Repeating until none remain [guarantees a solution](../../proofs/Geometry/TorusFiveArborRepairPeel.lean). A vector changing a single digit is one possibility. Simultaneous changes permit cancellations that are unavailable with one digit at a time.

When there is no solution, some subfamily covers every assignment and is minimal under deletion. Each of its equations has a private witness, an assignment caught by it alone. For every vector $v$, **zero or at least $p$** of the equations in this subfamily are affected. These [necessary conditions](../../proofs/Geometry/TorusFiveArborRepairCore.lean) have the form of a minimum distance constraint on a linear code. Finding a subfamily with the distance property alone does not establish a cover.

## Least periods and reuse

Write $f_a(r)=v_p(L(rp^a))$. The [all-width period theorem](../../proofs/Geometry/TorusFiveArborRepairPeriod.lean) gives $f_a(r)\le b+1$ for $a>0$ precisely when for each $s\mid P(r)$ some list of $p^a\tau(r,s)$ entries admits digit choices avoiding these equations and permanent conflicts. This applies the [amplification criterion](../../TorusAmplify.lean), based on Henriksson's construction and finite test. Choosing the earlier digits remains an optimization problem. This is a structural description of the final step, with a sufficient elimination rule.

To obtain a [reusable cap](mixed-decomposition.md) take $b=a+d$ and impose separation at exponent $a+d+1$. Pairs whose columns differ at digit $j<a-1$ must already be separated, meaning $Y_i\not\equiv Y_l\bmod p^{j+d+2}$. Pairs with columns equal modulo $p^{a-1}$ only need to have distinct final heights modulo $p^{a+d+1}$. Each unresolved pair of this kind forbids [one difference equation](../../proofs/Geometry/TorusFiveArborRepairRoom.lean). This gives an [exact criterion for a separated lift](../../proofs/Geometry/TorusFiveArborRepairBase.lean), even starting with triples on lines.

## Ten digits at width 729

Consider a feasible graph on $3^6$ by $3^{14}$. In each triple $i,i+243,i+486$ suppose two values of $z$ agree through ten digits. Pick one of those two values $w_i$. Require
$$
w_i\not\equiv w_j\pmod{3^{t+7}}\quad
\text{for }t=v_3(j-i)<4.
$$

Keep columns $i$ and use heights $3w_i$ at exponent eleven. We can now freely choose the eleventh digit of the outputs $w_i$, which gives the twelfth digit of the actual heights. The [majority count](majority-lines.md) proves that [every remaining triple gives a genuine equation](../../proofs/Geometry/TorusFiveArborRepairLive.lean). Thus there is no permanent conflict. At three, the equations have only two forms up to signs and reordering,
$$
x_i-x_j=c\qquad\text{or}\qquad x_i+x_j+x_l=c.
$$
This follows by taking $W$ equal to $0,1,2$ in the field. The [equation theorem](../../proofs/Geometry/TorusFiveArborRepairPopular.lean) works at every prime and for arbitrary group sizes $p^k$ under the count condition.

If the equations can all be avoided, the [corrected graph gives a block](../../proofs/Geometry/TorusFiveArborRepairBlock.lean), which implies $L(729)=4\,782\,969$. Otherwise the equations contain a minimal cover as above. In particular a sequence of simultaneous changes affecting just one or two remaining equations at a time suffices if it removes every equation. See [ten729 and sparse729](../../proofs/Geometry/TorusFiveArborRepair729.lean). Whether the required graph exists remains open.

With [unanimous agreement through eleven digits](correcting-representatives.md), the system can always be repaired under the same restriction on pairs with $t<4$.

The [geometric test for extra equations](extra-equations.md) detects exactly two types of nonpermanent obstructions after suitable reductions. For unrestricted prescribed lists, [one-digit lifts can encode every finite graph coloring problem](graph-lifts.md), even with just two primes in the width. This leaves open a simple arithmetic rule for optimal lists.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
