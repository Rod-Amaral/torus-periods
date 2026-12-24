# Reviewing the divisibility bound

For every width $m>1$, every positive period $M$ satisfies $m^2\mid 2M$. Here is a route through [Paper I, Sections 1–4](../output/pdf/Torus-families.pdf) and the formalization. It avoids the large finite case analyses at prime cubes and powers of three.

## Check the statement first

1. Read [Line and Cap](../TorusBase.lean#L22). The direction and the two multipliers are integers. The coordinates wrap separately, and the same direction is used for both points relative to the anchor.
2. Read [HasSet](../TorusSets.lean#L16) and [tau_isGreatest](../TorusSets.lean#L87). They connect genuine sets of distinct points to the numerical maximum when the width exceeds one and the height is positive.
3. Read [SetPeriod and setPeriod_iff](../TorusExact.lean#L38). The former quantifies over **every** positive height. The latter rewrites the condition as an equality of numerical maxima.
4. The [last two lines](../TorusAll.lean#L64) apply that equivalence and the [arithmetic conclusion](../TorusFloor.lean#L87). Neither step assumes that $M$ is the least period.

## The 17-module argument

The following groups cover the complete project import closure of `TorusFloor`. The 39-module target `TorusAll` also imports the statement about genuine sets and results on other topics. The smaller target uses `IsPeriod`, the equivalent numerical version.

| Read in this order | What the proof needs |
| --- | --- |
| [Base](../TorusBase.lean), [sets](../TorusSets.lean) | Check the convention for repeated projected points and the switch to sets. |
| [CRT](../TorusCRT.lean), [digits](../TorusDigits.lean), [product](../TorusProduct.lean) | Project a cap to coprime components. The converse construction uses a list of labels, one digit block per input digit and a separate argument when exactly two labels agree. |
| [Period](../TorusPeriod.lean), [saturation](../TorusSaturation.lean), [combination](../Torus.lean) | Truncate each height exponent only once the product bound is attained. This yields a period at which all $2m$ points fit. |
| [Least](../TorusLeast.lean), [amplification](../TorusAmplify.lean) | For $p^a\parallel m$ and $b=v_p(M)$, test complementary height one. Monotonicity along multiples and gcd reduction for any period force a full configuration at $(p^a,p^b)$. |
| [Relations](../TorusRelations.lean), [pivot](../TorusPivot.lean), [kernel count](../TorusKernel.lean) | The modular equation for a partner either has no solution or has as many solutions as the gcd of its coefficient with the modulus. These files supply the counts with multiplicity. |
| [Shears](../TorusShear.lean), [layers](../TorusLayers.lean) | At a fixed anchor, changing the target while preserving its first $j$ digits leaves all small-gcd contributions unchanged. The anchor's own contribution forces another match. Repeat until the target coordinate is exact. |
| [Directions](../TorusDirections.lean), [floor](../TorusFloor.lean) | Count the available parameters and the demand over all layers. With $d=p^a$ and $h=b-a$, the comparison is $a(d-d/p)\le h(d-d/p)+d/p$. Odd $p$ gives $b\ge2a$, whereas two gives $b\ge2a-1$. Combine these inequalities. |

The distinction between counting parameters and counting lines matters. At a fixed parameter, two different partners would give a forbidden collinear triple. Different parameters may describe the same line. The proof charges each parameter individually on both sides of the inequality.

## Rebuild just the chosen argument

After [installing the pinned dependencies](verification.md#repeat-on-a-second-machine), choose one line. Each rebuilds the indicated target and its imports in a temporary directory and then invokes Lean's own kernel replay.

```sh
lake env python tools/review.py --build TorusFloor
lake env python tools/review.py --build TorusAll
lake env python tools/review.py --build TorusOddPowers
```

The last line checks the [stronger lower divisor](../TorusOddPowers.lean#L33), including the repeated odd primes. It needs 58 project modules. The [full procedure](verification.md#repeat-on-a-second-machine) also uses a different checker. For other claims use the [theorem index](theorems.md#start-with-one-theorem).
