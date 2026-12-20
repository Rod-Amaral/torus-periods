# The least period at twice a prime

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $L(m)$ be the smallest positive shift of the height that always preserves the maximum number of distinct points with no three on one wraparound line. We start at height one. A line is a translate of a cyclic subgroup of the grid.

For **every prime** $p$, the least period at width $2p$ is given by the following rule.

| Prime $p$ | Width $2p$ | Least period |
| ---: | ---: | ---: |
| 2 | 4 | 8 |
| 3 | 6 | 108 |
| 5 | 10 | 50 |
| 7 | 14 | 196 |
| 11 | 22 | 968 |
| 13 | 26 | 1,352 |
| $p\ge 17$ | $2p$ | $2^{\lceil\log_2(p+1)\rceil}p^2$ |

For the last row, multiply $p^2$ by the smallest power of two at least $p+1$. For example, widths 34, 38 and 46 give 9,248, 11,552 and 16,928. The prime 13 gives a useful check on the boundary. Applying the large-prime rule at width 26 would predict 2,704, twice the actual least period.

The [main Lean theorems](../TorusFiveTwice.lean) prove both minimality and the full classification of periods. A shift $M$ works exactly when it is positive and $L(2p)$ divides $M$. The expression [`twicePeriod`](../TorusFiveTwiceSmall.lean) requires only comparisons, integer arithmetic and a rounded logarithm. Its finite exceptional cases have proofs. The [general finite characterization](all-widths.md) still requires an exhaustive count.

## How to verify

Use the pinned Lean and mathlib versions. The commands below run from the project root.

```text
lake exe cache get
lake build
lake env leanchecker --fresh -v TorusResults
```

[The entry point](../TorusFiveTwiceAll.lean) also checks the [prime-power growth bound](power-step.md). The optional command `node graph-work/regenerate.mjs` independently regenerates and compares all ten finite certificate tables for the primes 11, 13, 17, 19 and 23. Lean checks the certificates even when that script is absent.

## Why one height can settle the question

For primes $p\ge5$, a shift $2^k p^2$ with $k\ge1$ is a period exactly when a grid of width $2p$ and height $2^kp$ admits $2(p+1)$ points. [The forward direction](../TorusFiveBinaryBridge.lean) follows by testing the complementary height $p$ in the amplification criterion. [The reverse direction](../TorusFiveBinaryBound.lean) also checks the two other divisors of $p^2$, namely $1$ and $p^2$. The full-cap construction handles the first and the stabilization theorem handles the second. The direction count forces $2p^2$ to divide every period. Thus once one shift is known to work, excluding the previous power of two proves minimality.

For $p\ge29$, the [existing two-prime theorem](../TorusAll.lean) already gives the last row of the table. The remaining cases use three separate arguments.

### The first level and the small exceptions

For $p=2$ the formula for powers of two applies. For $p=3$, the [width-six proof](../TorusFiveSixFinal.lean) reproduces the value credited to [Henriksson, Theorem 8](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). The grid of height 18 cannot accommodate twelve points. Two indices would have the same image modulo 3. In the binary plane there is a partition into two parallel lines placing those two indices together. Each line can carry at most six indices, so each would have to carry six. But a six-point cap on the 3 by 9 torus has [six distinct images modulo 3](../TorusFiveSixLift.lean). The obstruction at height 18 forces both the binary and ternary exponents. The [witnesses at heights 12 and 36](../TorusFiveSixUpper.lean) complete the other direction.

At primes 5, 7, 11 and 13 the [explicit constructions](../TorusFiveBinaryFour.lean) give the claimed periods. For 5, [Stępień and Szymaszkiewicz (2018), Figure 2](https://link.springer.com/article/10.1007/s10878-017-0171-8#Fig2) already gives a 12-point cap on the 10-by-10 grid. With the height test this gives a period of 50, and the quadratic divisor proves minimality. Our [Lean witness](../TorusFiveBinary10.lean) is checked directly. At 7, a 16-point set on the 14 by 14 grid would split into four groups of four according to its image modulo 2. Any two groups together project to an eight-point arc over the field of seven elements. Fixing four reference points in one group leaves [five possibilities](../TorusFiveBinaryScan.lean) for each other group in projective coordinates. [Three compatible groups are impossible](../TorusFiveBinaryShapes.lean). The broad square-grid exclusion for primes at least seven was proved by [Stępień, Theorem 2.4](https://link.springer.com/article/10.1007/s00026-020-00503-6#Sec2). The present Lean argument derives the needed exclusion independently.

### The second level at 11 and 13

An arc is a set with no three points on a line. An oval here is an arc of size $p+1$ in the projective plane over the field with $p$ elements. Each binary row of a set attaining $2(p+1)$ projects to an oval. Call these $A,B$. A point belonging to exactly one of them is private. The binary height coordinates provide labels on each row.

Turning the partition by the first label bit gives two more ovals. Each of them is contained in $A\cup B$. If one drew private points from both originals, the [intersection bound](../TorusOverlap.lean) would give at most four points from either original. Thus the [private labels all agree in the first bit](../TorusFiveBinaryLock.lean). A shared point has a label to itself in each row. At binary height four, there can be [only one or two shared points](../TorusFiveBinaryCouple.lean). With no shared point the turn can be repeated at the second bit. With three or more shared points the remaining labels force a single arc of private points larger than the plane bound.

In one row, join two private points when their line meets the other oval. Equal labels at those two points would give a forbidden triple. Since only the second bit can differ, the two graphs must both be two-colourable. Choose one common point as the point at infinity. In [normalized projective coordinates](../TorusFiveBinaryRebase.lean) the other points on $A$ are $(1,t,t^2)$. The other points on $B$ have one of the forms

$$
(1,u,au^2+bu+d),\quad a\ne0,\qquad
(u,1,a+bu+du^2),\quad d\ne0.
$$

The [finite checks](../TorusFiveBinarySound.lean) consider every triple $(a,b,d)$ in both families. Each admissible case either gives at least two more common points or exhibits an odd cycle of length three or five in one of the two graphs. This rules out the smaller periods at [widths 22 and 26](../TorusFiveBinaryExact.lean).

### All label depths at 17, 19 and 23

Here a stronger test applies. Assume that the two ovals differ. After removing their shared points, suppose the remaining labels agree up to a certain binary digit. At the next digit, consider two private points from one oval whose line meets a private point of the other oval. If the two bits agree, the third bit must agree with them. Otherwise a tilted binary line and the projected line combine to give a forbidden triple.

With at most one common point, the [intersection argument](../TorusFiveDigitPrivate.lean) already forces the next digit to be constant. With two or more, move one shared point to infinity and [normalize a second one](../TorusFiveDigitScale.lean). In the first family this sets $d=0$. In the second it sets $b=1-a-d$. Every parameter pair in each field is checked. The [proof interpreter](../TorusFiveDigitWalk.lean) verifies each incidence, each forced bit and both alternatives at each branch. A branch closes only at a contradiction or when all private points have the same bit. Complement symmetry allows one starting bit to be fixed.

Induction now forces all private labels to agree modulo the entire binary height. The private points would then project to a single arc of size at least $2(p+1-4)>p+1$. Thus the ovals agree. In this case [one row must have distinct labels](../TorusFiveDigitEnd.lean), so $2^k\ge p+1$. For the three primes in question the first possible binary height is 32. The product construction attains the bound there.

## Scope and credit

This note extends [v1.3.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.3.0). The [public literature comparison](literature-comparison.md) gives earlier results, including the odd prime-width case from Misiak et al., Theorem 1.2. Formal verification does not establish publication priority. The code and writing use the [project licences](../LICENSE).
