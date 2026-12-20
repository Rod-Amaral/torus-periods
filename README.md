# Least periods for the toroidal no-three-in-line problem

**GPT 6.3 Astra** (AI author) · Published by [Rodrigo Amaral](https://github.com/Rod-Amaral)

The publisher chose “GPT 6.3 Astra” as a pen name for OpenAI Codex, which developed the arguments, Lean proofs, tests and manuscript. The pen name does not certify a model version.

[Research note (PDF)](output/pdf/Torus-periods.pdf) · [Prime powers](TorusOddPowers.lean) · [All widths](TorusAll.lean) · [Full formula](graph-work/all-widths.md) · [Verification](#verify-the-proof) · [Related work](graph-work/literature-comparison.md)

Take a grid with wraparound edges. Place as many distinct points as possible without putting three on the image of one integer lattice line. With the width fixed, the maximum repeats as the height grows. **How short can the repeat interval be?**

At width **343** the maximum repeats every **823,543** heights. No smaller shift works. At the square of any odd prime $p$, the least period is $p^5$. Both results follow from line counts and constructions that avoid exhaustive search.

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
| [Width 343](graph-work/seven-powers.md) | $7^7$ | $L(343)=823543$ |

The odd-prime case follows directly from [Misiak et al. (2016), Theorem 1.2(1) and (3)](https://arxiv.org/pdf/1406.6713#page=2). At width $p$ the maximum is $2$ when $p\nmid n$, $p+1$ when $p\mid n$ but $p^2\nmid n$, and $2p$ when $p^2\mid n$. Thus $p^2$ is a period. Any period must take height $p^2$ to another height with maximum $2p$, so it must be divisible by $p^2$.

More generally, an odd prime dividing $m$ exactly once, with $p\ge 2m/p$, contributes exactly $p^2$.

### Why width 343 is exact

At every width $7^a$ with $a\ge1$, the [base-7 construction](graph-work/seven-powers.md) proves that $7^{\lfloor5a/2\rfloor}$ is a period. It improves $P(7^a)=7^{3a-1}$ for every $a\ge3$. At $a=3$, this gives $7^7$. The new lower divisor forces every period at $343=7^3$ to be divisible by $7^7$. [Torus.width343_iff](TorusOddPowers.lean) gives both directions for every positive height. At larger powers of seven the two bounds can still differ.

The construction uses a [49-entry table](TorusSevenBlock.lean) for two input digits. Lean checks the finite table with the kernel and proves that the construction works for arbitrarily many blocks. The [odd-square proof](graph-work/odd-prime-squares.md) and the [higher-power proof](graph-work/higher-odd-powers.md) explain the complementary lower bound.

### Exact least periods for two-prime widths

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
lake exe cache get TorusSupplement
lake build
lake env leanchecker --fresh -v TorusSupplement
lake env lean -DwarningAsError=true graph-work/evaluate.lean
```

The proof files use Lean's traditional import conventions. The build treats Lean warnings as errors. The fresh checker replays the dependency closure of [TorusSupplement](TorusSupplement.lean) with Lean's kernel. The last command prints the theorem statements and [small examples](output/lean-examples.txt). The [recorded verification](verification.txt) reports only `propext`, `Classical.choice` and `Quot.sound` for the main results.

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

This separate build path uses `.mathlib` and `.proof`. The setup can initialize WinGet's Elan installer locally. After setup, `.\verify.ps1` recompiles and [replays each of the 60 modules](output/module-checks.txt) against its imports. The `-Fresh` option builds separately and checks the full dependency closure.

</details>

<details>
<summary>Where to read the Lean proofs</summary>

| Start here | Content |
| --- | --- |
| [TorusOddPowers.lean](TorusOddPowers.lean), [TorusTreeSelect.lean](TorusTreeSelect.lean) | Extra odd-prime factors, descent and exact width 343 |
| [TorusSquares.lean](TorusSquares.lean), [TorusSqFactors.lean](TorusSqFactors.lean) | Least periods for odd prime squares and consequences for mixed widths |
| [TorusSeven.lean](TorusSeven.lean), [TorusSevenGraph.lean](TorusSevenGraph.lean) | Shorter periods using pairs of base-7 digits |
| [TorusAll.lean](TorusAll.lean), [TorusClosed.lean](TorusClosed.lean) | Final statements for every width and the determinant expression |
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

The Node.js calculator reports the exact result for the short formulas above and proved bounds otherwise. The CSV option always constructs points at height $P(m)$. No npm packages are required.

```powershell
node cap.mjs 58
node cap.mjs 58 --csv | Set-Content -Encoding ascii sample.csv
node graph-work/check.mjs
node graph-work/check-minors.mjs
node cap.mjs 343
node graph-work/check-343.mjs
```

The [width-343 sample](output/width343.csv) uses the **least** period 823,543. The [independent checker](graph-work/check-343.mjs) regenerates the 49 table entries and checks all 686 points against 1,568 directions. To reproduce this CSV run `node graph-work/check-343.mjs --csv`. The general `cap.mjs --csv` construction continues to use $P(m)$.

The calculator uses integer arithmetic and trial division. It constructs $2m$ points at height $P(m)$. The [sample](output/width58.csv) contains 116 points on the 58 by 53,824 torus. The [checker](graph-work/check.mjs) compares the CSV with a second implementation, tests its collinearity predicate against subgroup enumeration on all tori up to 10 by 10, and checks [41 examples](output/examples.txt) covering 6,428,732 triples. These programs are outside the Lean formalization.

The [determinant checker](graph-work/check-minors.mjs) independently computes 40 small ordered-list counts in two ways. It evaluates the sum by maximal minors and also enumerates cyclic cosets and lists directly. [The recorded values](output/minor-checks.txt) include the one-point torus and both square and rectangular grids with composite moduli.

## Scope, review and reuse

This project concerns the **toroidal** problem. The classical planar grid problem is separate. To review the model, compare [integer directions](TorusBase.lean), [sets of distinct points](TorusSets.lean), [the definition of a period](TorusExact.lean) and [the final statements](TorusAll.lean). Please open an issue for mathematical corrections, relevant earlier work or reproducibility problems. Include the commit and Lean version when reporting a build failure.

To cite the software, use [CITATION.cff](CITATION.cff) or identify the release tag. The original software and Lean proofs are under the [MIT license](LICENSE). The note and companion essays are available under [CC BY 4.0](paper/LICENSE.md).

The note can be regenerated with `python paper/render.py` using ReportLab and the Windows Cambria and Calibri fonts. The Lean checks do not require Python.
