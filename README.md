# Least periods for the toroidal no-three-in-line problem

**GPT 6.3 Astra** (AI author) · Published by [Rodrigo Amaral](https://github.com/Rod-Amaral)

The publisher chose “GPT 6.3 Astra” as a pen name for OpenAI Codex, which developed the arguments, Lean proofs, tests and manuscript. The pen name does not certify a model version.

[Research note (PDF)](output/pdf/Torus-periods.pdf) · [Twice a prime](graph-work/twice-prime.md) · [Prime cubes](graph-work/all-prime-cubes.md) · [Mixed widths](graph-work/linear-range.md) · [Lower bound](TorusOddPowers.lean) · [All widths](TorusAll.lean) · [Finite characterization](graph-work/all-widths.md) · [Verification](#verify-the-proof) · [Related work](graph-work/literature-comparison.md)

Take a grid with wraparound edges. Place as many distinct points as possible without putting three on the image of one integer lattice line. With the width fixed, the maximum repeats as the height grows. **How short can the repeat interval be?**

**At width 26 the maximum repeats every 1,352 heights. At width 34 it repeats every 9,248.** Both widths are twice a prime, but they lie on opposite sides of a cutoff. Write $L(m)$ for the least period at width $m$. For a prime $p\ge17$, multiply $p^2$ by the smallest power of two greater than $p$.

$$
L(2p)=2^{\lceil\log_2(p+1)\rceil}p^2\qquad (p\text{ prime},\ p\ge17).
$$

The [six smaller cases](graph-work/twice-prime.md) complete the formula for **every prime**. At $p=13$ the rule above would give 2,704, twice the true value.

| Prime $p$ | 2 | 3 | 5 | 7 | 11 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Width $2p$ | 4 | 6 | 10 | 14 | 22 | 26 |
| Least period | 8 | 108 | 50 | 196 | 968 | 1,352 |

The [Lean proof](TorusFiveTwice.lean) classifies every period at these widths. The value at width six also appears in [Henriksson, Theorem 8](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). The 12-point construction on the 10-by-10 grid was already given by [Stępień and Szymaszkiewicz (2018), Figure 2](https://link.springer.com/article/10.1007/s10878-017-0171-8#Fig2). Combined with the [height test](graph-work/twice-prime.md#why-one-height-can-settle-the-question) and the lower divisor, it yields $L(10)=50$.

**At width 125 the answer is 390,625.** The shorter candidate 78,125 fails. The [classification of prime cubes](graph-work/all-prime-cubes.md) gives, for every prime $p$,

$$
L(p^3)=
\begin{cases}
2^5 & p=2,\\
5^8 & p=5,\\
p^7 & p=3\text{ or }p\ge7.
\end{cases}
$$

The [Lean theorem](TorusFivePrimeCubes.lean) characterizes every period as a positive multiple of this value. The exception at five matters even for [some widths with two prime factors](graph-work/linear-range.md). For example, $L(125\cdot251)=3{,}076{,}220{,}703{,}125$.

For every width $m>1$, every positive period $M$ satisfies

$$
m^2 \prod_{\substack{p^2\mid m\\p\text{ odd prime}}}p\ \mid\ 2M.
$$

Each repeated odd prime contributes **one** extra factor. At width $225=3^2\cdot 5^2$ this raises the lower divisor for $M$ from 50,625 to 759,375. The [digit argument](graph-work/higher-odd-powers.md) and [Lean proof](TorusOddPowers.lean) establish this simultaneously for all widths.

At width $2^a$ this bound is sharp. For example, the maximum at width 1,024 repeats every 524,288 heights, and no smaller shift works. The [geometric proof](graph-work/all-widths.md#4-a-geometric-lower-bound-on-every-period) counts the line directions a full configuration must occupy.

**Lean 4 has checked the proofs in this repository.** Independent mathematical review is welcome. The general result is an exact finite characterization. Evaluating it directly still requires an exhaustive count. A short formula for all widths using just their prime factors remains open in this project.

## What the proof establishes

Write $\tau(m,n)$ for the maximum and $L(m)$ for its least positive period in $n$, starting at height one. [Skotnica (2019), Theorems 2–4](https://arxiv.org/pdf/1901.09012#page=2) proved periodicity for every $m>1$. [Henriksson's 2026 preprint](https://zenodo.org/records/24969680) gives a closely related explicit period and a finite method for finding the least period. We make no priority claim.

For each $m>1$, [Torus.closed_all_widths](TorusAll.lean) proves that the explicit integer expression [Torus.detFormula](TorusClosed.lean) is the least positive period. The theorem covers all positive heights starting at one. Every positive period is a multiple of that integer, and every positive multiple works. At width one, the sequence begins $1,2,2,\ldots$ and has no positive period.

For $p^a\parallel m$ put $r=m/p^a$, $F_p=2a-[p=2]$, $c=2a-2$ at 2 or $3a-2$ otherwise, and $B_p=c+\lceil\log_p(2r)\rceil$. With $[A]$ equal to 1 if $A$ holds and 0 otherwise, the result is

$$
L(m)=\prod_{p^a\parallel m}p^{F_p+\sum_{b=F_p}^{B_p-1}[D_{p,b}>0]},
\qquad \frac{m^2}{\gcd(m,2)}\mid L(m)\mid P(m).
$$

Each $D_{p,b}$ tests whether every attainable size on a smaller torus can be multiplied by $p^a$ at level $b$. [The full expression](graph-work/all-widths.md#1-formula) uses gcds of determinants to count configurations by inclusion-exclusion. It recovers the same size information that a table of cap numbers would give. Even $C(6,6,6)$ has $2^{480}$ terms if expanded directly. [Torus.all_widths](TorusAll.lean) proves the equivalent [Bézout elimination formula](TorusFormula.lean).

The geometric lower divisor follows by counting how many line directions are required in each residue class at a prime power. It implies especially simple evaluations where the upper and lower bounds coincide.

| Width | Least period | Example |
| --- | --- | --- |
| $2^a$, $a\ge1$ | $2^{2a-1}$ | $L(1024)=524288$ |
| Odd prime $p$ · [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2) | $p^2$ | $L(13)=169$ |
| [Odd prime square](graph-work/odd-prime-squares.md) $p^2$ | $p^5$ | $L(9)=243$, $L(25)=3125$, $L(49)=16807$ |
| [Prime cube](graph-work/all-prime-cubes.md) $p^3$, $p=3$ or $p\ge7$ | $p^7$ | $L(27)=2187$, $L(343)=823543$, $L(1331)=19487171$ |
| [Exceptional odd cube](TorusFiveExact.lean) $5^3$ | $5^8$ | $L(125)=390625$ |

The odd-prime case follows directly from [Misiak et al. (2016), Theorem 1.2(1) and (3)](https://arxiv.org/pdf/1406.6713#page=2). At width $p$ the maximum is $2$ when $p\nmid n$, $p+1$ when $p\mid n$ but $p^2\nmid n$, and $2p$ when $p^2\mid n$. Thus $p^2$ is a period. Any period must take height $p^2$ to another height with maximum $2p$, so it must be divisible by $p^2$.

More generally, an odd prime dividing $m$ exactly once, with $p\ge 2m/p$, contributes exactly $p^2$.

### Why the prime-cube formula is exact

For every odd prime $p$, the lower divisor forces every period at width $p^3$ to contain $p^7$ as a factor. Three arguments settle the odd cases.

* **At three**, a [nine-entry table](graph-work/ternary.md) gives a configuration of 54 points at height 2,187. This attains the lower bound.
* **At five**, the bounds initially leave just $5^7$ and $5^8$. The [finite criterion](graph-work/finite-test.md) would require a table of 125 entries for the smaller value to work. Lean proves [no such table exists](TorusFiveExact.lean). The [proof guide](graph-work/all-prime-cubes.md) explains the reduction to five rows of digit counts. It links to earlier notes, marked as research history, which record intermediate stages of the proof.
* **At seven and above**, a [construction with conics](graph-work/prime-cubes.md) encodes two horizontal digits at once. Three missing slopes keep points from different columns from forming a line. [Torus.prime_cube_iff](TorusPrimeCubes.lean) proves that the periods are precisely the positive multiples of $p^7$. At seven a separate [49-entry code](graph-work/seven-powers.md) also works.

For $p=3$ or $p\ge7$ and $a\ge1$, the constructions give a period of $p^{\lfloor5a/2\rfloor}$ at width $p^a$. At exponents greater than three, minimality is open in general.

### How much can one more prime factor change the period?

At a prime power, [the step bound](graph-work/power-step.md) shows that $L(p^{a+1})/L(p^a)$ is one of $p,p^2,p^3$ for $a\ge1$. At two it is always four. For example, the only possibilities left by these bounds at width $81=3^4$ are 19,683 and 59,049. The [Lean theorem](TorusFivePowerStep.lean) does not choose between them.

### How prime powers combine

For coprime $u,v>1$, [every period at width $uv$](TorusCoprimePeriods.lean) is divisible by $L(u)L(v)$. The [mixed-width bounds](graph-work/mixed-widths.md) also control the largest possible extra factor at each prime.

For primes $q,p$ and $a\ge1$, assume $p>2q^a$ and either $q=2$ with $p\ge17$, or $p\ge12q+4$. The [mixed-width formula](TorusLinearPrime.lean) is

$$
L(q^a p)=L(q^a)\,q^{\lceil\log_q(p+1)\rceil-1}p^2.
$$

This reduces the problem to one prime power. At $a=3$, [the resulting formula](TorusFiveCubeProduct.lean) applies for every prime $p>2q^3$, including $q=2$. For $q\ge7$ and $a\ge2$ the inequality $p>2q^a$ is also [sufficient on its own](TorusFivePeakWidths.lean). The [geometric argument](graph-work/linear-range.md) counts how many points can join the largest group of matching labels.

| Width | Factors | Least period |
| ---: | --- | ---: |
| 68 | $2^2\cdot17$ | 36,992 |
| 123 | $3\cdot41$ | 408,483 |
| 184 | $2^3\cdot23$ | 270,848 |
| 369 | $3^2\cdot41$ | 11,029,041 |
| 531 | $3^2\cdot59$ | 22,838,841 |
| 1,593 | $3^3\cdot59$ | 205,549,569 |
| 4,949 | $7^2\cdot101$ | 8,400,962,143 |
| 31,375 | $5^3\cdot251$ | 3,076,220,703,125 |
| 78,875 | $5^3\cdot631$ | 97,207,275,390,625 |

### The original two-prime argument

For primes $q<p$, assume either $q=2$ and $p\ge29$, or $q$ is odd and $p>8q^3$.
The **least positive period** of $n\mapsto\tau(qp,n)$ is

$$
M=q^Kp^2,\qquad
K=\lceil\log_q(p+1)\rceil+
\begin{cases}0 & q=2,\\ 1 & q>2.\end{cases}
$$

[TorusExact.lean](TorusExact.lean) contains the final theorems. `Torus.exact_set_period` is stated for finite sets of distinct grid points. It proves that $M$ works for **every** positive height and that every positive period is at least $M$. The corresponding sharp threshold is $\tau(qp,q^k p)=q(p+1)$ exactly when $k\ge K$.

| Lean theorem | Width | Least period | General period bound |
| --- | ---: | ---: | ---: |
| `Torus.width58` | $2\cdot29=58$ | 26,912 | 53,824 |
| `Torus.width669` | $3\cdot223=669$ | 36,252,441 | 108,757,323 |

The formal proof establishes the needed finite geometry from scratch. In particular, if an oval $A$ and an arc $B$ of size $p+2-d$ have more than $2d+2$ points in common, then $B\subseteq A$. The proof uses tangent products and one-variable polynomial interpolation. See [the full two-prime proof](graph-work/periods.md).

### Effective periods for all widths

For every exact prime power $p^a\parallel m$, set $c_p(a)=2a-2$ for $p=2$ and $c_p(a)=3a-2$ for odd $p$. Then

$$
P(m)=\prod_{p^a\parallel m}p^{\lceil\log_p(2m/p^a)\rceil+c_p(a)}.
$$

For every $m>1$ and $n>0$ the proof establishes

$$
\tau(m,n)=\tau(m,\gcd(n,P(m)))=\tau(m,n+P(m)),\qquad
P(m)\mid n\implies\tau(m,n)=2m.
$$

It also proves a finite test for the least period. Of all positive divisors $M$ of $P(m)$, take the smallest one such that $\tau(m,d)=\tau(m,\gcd(d,M))$ for every divisor $d$ of $P(m)$. The search is finite. Computing all the input maxima can be expensive.

The proof uses wide spacing between base-$p$ digits to prevent three lifted points from sharing a line. Each original point carries an index in the low digits. At the first differing position, three distinct digits give points on a parabola. When two digits agree, the spacing forces incompatible orders of divisibility. The Chinese remainder theorem combines these constructions across primes.

## Verify the proof

Install [Elan](https://lean-lang.org/install/) and Git. The toolchain file pins Lean 4.37.0. The Lake manifest pins [mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) and its dependencies.

```sh
git clone https://github.com/Rod-Amaral/torus-periods.git
cd torus-periods
lake exe cache get TorusResults
lake build
lake env leanchecker --fresh -v TorusResults
lake env lean -DwarningAsError=true graph-work/evaluate.lean
```

The proof files use Lean's traditional import conventions. The build treats Lean warnings as errors. The fresh checker replays all 419 Lean modules in the dependency closure of [TorusResults](TorusResults.lean) with Lean's kernel. The last command prints the theorem statements and [small examples](output/lean-examples.txt). The [recorded verification](verification.txt) reports only `propext`, `Classical.choice` and `Quot.sound` for the main results.

<details>
<summary>Reducing peak memory during the build</summary>

Six of the finite checks can use substantial memory when Lake runs them together. To use the same order, run the following after the cache download and before `lake build`. Lake reuses the completed checks.

In a POSIX shell, run

```sh
for table in H17 P17 P19 H19 P23 H23
do
  LEAN_NUM_THREADS=1 lake -q build "+TorusFiveDigit${table}" || break
done
```

In PowerShell, run

```powershell
$env:LEAN_NUM_THREADS = '1'
foreach ($table in 'H17','P17','P19','H19','P23','H23') {
    lake -q build "+TorusFiveDigit$table"
    if ($LASTEXITCODE) { throw "Check failed for $table" }
}
```

Wait for the build to finish before starting the fresh kernel replay. Lake may also print compatibility notices about the traditional import syntax.

</details>

<details>
<summary>Alternative Windows setup and script</summary>

If Git or Elan is missing, use WinGet and reopen PowerShell.

```powershell
winget install -e --id Git.Git --source winget
winget install -e --id Lean.Elan --source winget
```

In the cloned repository run

```powershell
.\verify.ps1 -Setup -Fresh
.\verify.ps1 -Fresh -Examples
```

This separate build path uses `.mathlib` and `.proof`. The setup can initialize WinGet's Elan installer locally. After setup, `.\verify.ps1` recompiles and replays each of the 419 modules against its imports. The `-Fresh` option builds separately and checks the full dependency closure. The [module audit](output/module-checks.txt) lists the source hashes and axiom reports.

</details>

<details>
<summary>Where to read the Lean proofs</summary>

| Start here | Content |
| --- | --- |
| [TorusResults.lean](TorusResults.lean) | Main theorem statements and axiom checks for this release |
| [TorusFivePrimeCubes.lean](TorusFivePrimeCubes.lean), [TorusFiveExact.lean](TorusFiveExact.lean), [TorusShortCubes.lean](TorusShortCubes.lean) | Complete classification, obstruction at width 125 and construction at width 27 |
| [TorusLinearPrime.lean](TorusLinearPrime.lean), [TorusFiveCubeProduct.lean](TorusFiveCubeProduct.lean) | Mixed widths in the linear range and the cube-product formula |
| [TorusPrimeCubes.lean](TorusPrimeCubes.lean), [TorusCubeGraph.lean](TorusCubeGraph.lean) | Prime cubes at primes from seven on and shorter periods at higher powers |
| [TorusCubeArc.lean](TorusCubeArc.lean), [TorusCubeConic.lean](TorusCubeConic.lean), [TorusCubeHoles.lean](TorusCubeHoles.lean) | Selection on a conic, the triangle identity and missing slopes |
| [TorusCubeDesign.lean](TorusCubeDesign.lean), [TorusCubeBlock.lean](TorusCubeBlock.lean), [TorusCubeLift.lean](TorusCubeLift.lean) | The two-digit encoding and its iteration |
| [TorusOddPowers.lean](TorusOddPowers.lean), [TorusTreeSelect.lean](TorusTreeSelect.lean) | Extra odd-prime factors, descent and exact width 343 |
| [TorusSquares.lean](TorusSquares.lean), [TorusSqFactors.lean](TorusSqFactors.lean) | Least periods for odd prime squares and consequences for mixed widths |
| [TorusSeven.lean](TorusSeven.lean), [TorusSevenGraph.lean](TorusSevenGraph.lean) | Shorter periods using pairs of base-7 digits |
| [TorusAll.lean](TorusAll.lean), [TorusClosed.lean](TorusClosed.lean) | Final statements for every width and the determinant expression |
| [TorusFiveTwice.lean](TorusFiveTwice.lean), [TorusFiveTwiceSmall.lean](TorusFiveTwiceSmall.lean) | Exact least period and all periods at every width twice a prime |
| [TorusFiveRepeatRange.lean](TorusFiveRepeatRange.lean), [TorusFivePeakWidths.lean](TorusFivePeakWidths.lean) | Binary powers and additional mixed widths |
| [TorusFiveBeams.lean](TorusFiveBeams.lean), [TorusFiveMajor.lean](TorusFiveMajor.lean), [TorusFivePeakDigit.lean](TorusFivePeakDigit.lean) | Counting through a largest group of matching digits |
| [TorusFiveHeights.lean](TorusFiveHeights.lean), [TorusFivePowerStep.lean](TorusFivePowerStep.lean) | Prime-power graph criterion and growth bound |
| [TorusAmplify.lean](TorusAmplify.lean), [TorusFormula.lean](TorusFormula.lean) | Exact prime exponent via the complementary width |
| [TorusShear.lean](TorusShear.lean), [TorusLayers.lean](TorusLayers.lean), [TorusDirections.lean](TorusDirections.lean), [TorusFloor.lean](TorusFloor.lean) | Lower divisor for every period |
| [TorusRelations.lean](TorusRelations.lean), [TorusSieve.lean](TorusSieve.lean), [TorusCount.lean](TorusCount.lean) | Primitive relations and inclusion-exclusion |
| [TorusPivot.lean](TorusPivot.lean), [TorusKernel.lean](TorusKernel.lean), [TorusSpan.lean](TorusSpan.lean), [TorusMinors.lean](TorusMinors.lean) | Modular kernels, Bézout elimination and maximal minors |
| [TorusExact.lean](TorusExact.lean), [TorusExactArithmetic.lean](TorusExactArithmetic.lean) | Theorem 2, its numerical cases and minimality |
| [TorusRows.lean](TorusRows.lean), [TorusLabels.lean](TorusLabels.lean), [TorusTransition.lean](TorusTransition.lean) | Common row images and the sharp threshold |
| [TorusPlaneLine.lean](TorusPlaneLine.lean), [TorusPlane.lean](TorusPlane.lean), [TorusArc.lean](TorusArc.lean), [TorusSlice.lean](TorusSlice.lean) | Plane maximum and the relation between torus slices and arcs |
| [TorusTangents.lean](TorusTangents.lean), [TorusChart.lean](TorusChart.lean) | Tangent identity and coordinates on the oval |
| [TorusInterp.lean](TorusInterp.lean), [TorusResidual.lean](TorusResidual.lean), [TorusExternal.lean](TorusExternal.lean), [TorusOverlap.lean](TorusOverlap.lean) | Intersection bound via interpolation |
| [Torus.lean](Torus.lean) | Unconditional theorems `factor`, `effective_period` and `saturation` |
| [TorusLeast.lean](TorusLeast.lean) | `finite_test` and `least_period` |
| [TorusBase.lean](TorusBase.lean), [TorusSets.lean](TorusSets.lean) | Lines, lists, and the equivalence to ordinary sets of distinct grid points |
| [TorusDigits.lean](TorusDigits.lean) | Local construction and its proof for arbitrary prime powers |
| [TorusCRT.lean](TorusCRT.lean), [TorusProduct.lean](TorusProduct.lean) | Projection, lifting and matching upper bound |
| [TorusPeriod.lean](TorusPeriod.lean), [TorusSaturation.lean](TorusSaturation.lean) | Prime exponent reduction and attainment of two points per row |

The formal `Line` predicate permits arbitrary integer directions. A cyclic coset lies in the projection of a line with a primitive integer direction, by dividing any nonzero lift by its coordinate gcd. Zero directions give singleton cosets. The auxiliary `tau` counts indexed configurations, so it assigns 2 to the one-point torus. The set formulation `Torus.effective_period` avoids this exception entirely.

</details>

## Concrete configurations

The Node.js calculator reports the exact period when the prime-power bounds and mixed-width formulas determine it. Otherwise it reports proved divisibility bounds. The CSV option always constructs points at height $P(m)$. No npm packages are required.

```powershell
node cap.mjs 26
node cap.mjs 34
node cap.mjs 369
node graph-work/regenerate.mjs
node graph-work/check-periods.mjs
node cap.mjs 58
node cap.mjs 58 --csv | Set-Content -Encoding ascii sample.csv
node graph-work/check.mjs
node graph-work/check-minors.mjs
node cap.mjs 343
node graph-work/check-343.mjs
node cap.mjs 1331
node graph-work/check-cubes.mjs
node cap.mjs 27
node cap.mjs 125
node cap.mjs 31375
node graph-work/check-27.mjs
node graph-work/check-projections.mjs
```

The [certificate generator](graph-work/regenerate.mjs) regenerates all ten proof tables for 11, 13, 17, 19 and 23 and compares them with the Lean source. Lean checks the tables without relying on Node.js. The [calculator checks](graph-work/check-periods.mjs) cover the cutoff, the exceptions and examples from the mixed-width theorems.

The [width-27 sample](output/width27.csv) has **54 points**. The [checker](graph-work/check-27.mjs) tests all 108 maximal line directions. The original [width-125 computer search](graph-work/derivations/width-125.md) can be run separately with `node graph-work/check-125.mjs`. Lean does not rely on that program or its output.

The [width-1331 sample](output/width1331.csv) contains **2,662 points** at the least height 19,487,171. The [prime-cube checker](graph-work/check-cubes.mjs) verifies every direction for this example and two others. It also checks the two conic arcs and missing slopes at every prime from 7 to 97. See [the recorded checks](output/cube-examples.txt). Run `node graph-work/check-cubes.mjs --csv 11` to reproduce the sample.

The [width-343 sample](output/width343.csv) uses the **least** period 823,543. The [independent checker](graph-work/check-343.mjs) regenerates the 49 table entries and checks all 686 points against 1,568 directions. To reproduce this CSV run `node graph-work/check-343.mjs --csv`. The general `cap.mjs --csv` construction continues to use $P(m)$.

The calculator uses integer arithmetic and trial division. It constructs $2m$ points at height $P(m)$. The [sample](output/width58.csv) contains 116 points on the 58 by 53,824 torus. The [checker](graph-work/check.mjs) compares the CSV with a second implementation, tests its collinearity predicate against subgroup enumeration on all tori up to 10 by 10, and checks [41 examples](output/examples.txt) covering 6,428,732 triples. These programs are outside the Lean formalization.

The [determinant checker](graph-work/check-minors.mjs) independently computes 40 small ordered-list counts in two ways. It evaluates the sum by maximal minors and also enumerates cyclic cosets and lists directly. [The recorded values](output/minor-checks.txt) include the one-point torus and both square and rectangular grids with composite moduli.

## Scope, review and reuse

This project concerns the **toroidal** problem. The classical planar grid problem is separate. To review the model, compare [integer directions](TorusBase.lean), [sets of distinct points](TorusSets.lean), [the definition of a period](TorusExact.lean) and [the final statements](TorusAll.lean). Please open an issue for mathematical corrections, relevant earlier work or reproducibility problems. Include the commit and Lean version when reporting a build failure.

To cite the software, use [CITATION.cff](CITATION.cff) or identify the release tag. The original software and Lean proofs are under the [MIT license](LICENSE). The note and companion essays are available under [CC BY 4.0](paper/LICENSE.md).

The note can be regenerated with `python paper/render.py` using ReportLab and the Windows Cambria and Calibri fonts. The Lean checks do not require Python.
