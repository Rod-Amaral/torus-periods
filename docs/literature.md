# Prior work and the scope of the period results

**Literature review, 22 December 2026** · [Main results](results.md) · [Formal statements](../TorusReview.lean) · [Earlier comparison](../graph-work/literature-comparison.md)

The central question fixes $m>1$ and asks for the least positive period of $n\mapsto\tau(m,n)$ from $n=1$. Here $\tau$ counts distinct points with no three on the image of an integer lattice line. Three other questions can easily be confused with it. What is the maximum on a single square? When do $2m$ points first fit? How can one find *some* period? This review compares like statements and identifies direct corollaries of earlier work.

**Bottom line.** Periodicity, a general digit construction, a finite way to recover the least period, the odd-prime formula and the value 108 at width six all have earlier sources. The claims to scrutinize here are the sharper lower bounds, the exact periods in specific families, the distribution theorems and structural results for genuine caps. Parts of the auxiliary splitting problem already follow from [earlier work on measurements](counting-precedents.md). I found no matching general statement for those extensions in the sources checked. This is a report of a search, with no claim of priority.

## Source status

The papers by [Misiak et al.](https://doi.org/10.1016/j.disc.2015.08.006) and [Skotnica](https://doi.org/10.1016/j.disc.2019.111611) appeared in *Discrete Mathematics*. There are also journal publications on square grids by [Stępień and L. Szymaszkiewicz](https://doi.org/10.1007/s10878-017-0171-8) and [Stępień](https://doi.org/10.1007/s00026-020-00503-6). We cite the [2012 arXiv version of Fowler et al.](https://arxiv.org/abs/1203.6604) and identify the seminar slides separately. We have not verified a refereed edition of the Fowler paper.

We treat [Henriksson’s Zenodo preprint](https://zenodo.org/records/24969680) as **unrefereed**. Its [first page](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=1) labels it an AI-generated draft and describes the width-six proof as computer-assisted. The [AI disclosure on page 10](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=10) attributes the main AI contribution to “GPT-6.2 Astra”. In this project “GPT 6.3 Astra” is a publisher-chosen pen name. The names alone establish no model provenance. Neither a public deposit nor a successful Lean build establishes independent peer review.

## Direct antecedents

| Source | Result relevant to this repository | Consequence for attribution |
| --- | --- | --- |
| [Fowler, Groot, Pandya and Snapp (2012), Sections 1–2](https://arxiv.org/pdf/1203.6604#page=2) | The discrete torus model, its cyclic-subgroup formulation and bounds and constructions for specific prime moduli. | Credit this source for the formulation and early special cases. |
| [Misiak, Stępień, A. Szymaszkiewicz, L. Szymaszkiewicz and Zwierzchowski (2016), Theorems 1.1–1.2](https://arxiv.org/pdf/1406.6713#page=2) | The bound $2\gcd(m,n)$ and exact maxima for coprime sides or prime gcd. | For odd prime width, the possible maxima are $2,p+1,2p$ according as $v_p(n)=0,1,\ge2$. The period $p^2$ follows immediately. The gcd-two case also gives $L(2)=2$. |
| [Skotnica (2019), Theorems 2–4](https://arxiv.org/pdf/1901.09012#page=2) | Periodicity for every fixed width, attainment at $p^{(a-1)p+2}$ for width $p^a$, and periodicity with the first full height at prime powers. | That first full height is necessarily the least period. The unresolved task in general is to evaluate it. |
| [Skotnica, seminar slides, p. 11](https://kam.mff.cuni.cz/~dsemweb/1920/skotnica.slides.pdf#page=11) | Full attainment at $2^{2a-1}$ for width $2^a$. | The attainment exponent was public. The [divisibility proof](../TorusFloor.lean) addresses the matching lower bound. |
| [Stępień and L. Szymaszkiewicz (2018), Theorem 3.1 and Figs. 1–2](https://link.springer.com/article/10.1007/s10878-017-0171-8) | The $2p+2$ bound on the $2p$ square and attainment at $p=3,5$. | The 12-point example at width 10 was known. The [period argument](../graph-work/twice-prime.md) uses additional facts about other heights. |
| [Stępień (2020), Theorem 2.4](https://link.springer.com/article/10.1007/s00026-020-00503-6#Sec2) | Excludes the $2p+2$-point oval on this square for $p\ge7$. | This already excludes equality at the first square in the binary threshold argument. A threshold for every higher binary exponent requires further work. |
| [Henriksson (2026), Lemma 3, Theorems 1 and 4, Corollary 6 and Theorem 8](https://zenodo.org/records/24969680/files/Torus-Periods.pdf) | Digit graph, product with labels, reduction to a gcd, recovery of the least period from a finite table and the width-six calculation. | These are predecessors of the general method. Describe the Lean development as a formal proof with refinements. Do not claim the first finite solution. |

At width six [Skotnica, p. 4](https://arxiv.org/pdf/1901.09012#page=4) reported heights 36 and 54 attaining the maximum and explained the conjectural value 108. [Henriksson, Theorem 8](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=8) reports the full table and the required strict changes from a computer-assisted proof. Distinguish the conjecture, the later argument and the [formal proof in this repository](../TorusFiveTwice.lean).

## The Henriksson comparison in detail

The PDF title is *An explicit period and a polynomial formula for no three in line on finite tori*. Two deposits by Adam Henriksson have short archive titles, [tp v1](https://doi.org/10.5281/zenodo.24969178) and [tp2](https://doi.org/10.5281/zenodo.24969680), both dated 8 December 2026. We checked the files against Zenodo’s listed checksums. A comparison of the extracted text with whitespace normalized found a single difference, the ending page of the Bach–Sorenson reference on p. 10. We cite the second record throughout. The short titles are a reason that searching the PDF title alone can miss this work.

For $p^a\parallel m$ put $r=m/p^a$. The exponent in Henriksson’s $U(m)$ is

$$
\lceil\log_p(2r)\rceil+
\begin{cases}
\max(a,2a-2)&p=2,\\
3a-2&p>2 .
\end{cases}
$$

The [general period here](../TorusPeriod.lean) replaces the binary additive term by $2a-2$. Thus it halves $U(m)$ exactly for $m\equiv2\pmod4$. The formulas otherwise agree. In particular both give the same *upper bounds* at odd prime powers. Neither expression is asserted to be minimal for every width.

[Corollary 6, p. 7](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=7) takes, for each prime, the largest valuation among divisors where dropping that prime changes the maximum, with default zero. The [Lean amplification criterion](../TorusAmplify.lean) asks when all required sizes at a complementary width can be multiplied by the entire prime-power factor. The [inclusion–exclusion formula](../graph-work/all-widths.md) still encodes exhaustive search. Its raw expansion for $C(6,6,6)$ contains $2^{480}$ terms.

The preprint’s separate polynomial evaluation and prime-representative arguments are outside this formalization. Its Hypothesis E belongs to the prime search estimates in Theorem 7. It is not a premise of the digit construction, Corollary 6 or this project’s period theorems.

## Which numbers improve a general upper bound?

The first two columns of bounds below evaluate formulas at the stated width. They do not describe the best result obtainable by every method in each source.

| Width | Henriksson $U$ | Repository $P$ | Least period proved here |
| ---: | ---: | ---: | ---: |
| 58 | 107,648 | 53,824 | [26,912](../TorusExact.lean) |
| 81 | 177,147 | 177,147 | [59,049](../proofs/Growth/TorusFiveWingExact.lean) |
| 125 | 390,625 | 390,625 | [390,625](../TorusFiveExact.lean) |
| 243 | 4,782,969 | 4,782,969 | [531,441](../proofs/Geometry/TorusFiveArborLoneCount.lean) |
| 343 | 5,764,801 | 5,764,801 | [823,543](../TorusPrimeCubes.lean) |
| 669 | 108,757,323 | 108,757,323 | [36,252,441](../TorusExact.lean) |

## Prime powers and first attainment

At width $p^a$, [Skotnica, Theorems 3 and 4](https://arxiv.org/pdf/1901.09012#page=2) ensure that the height $F$ where $2p^a$ points first fit exists and is a period. Any smaller period would give the same maximum earlier. Thus $L=F$ in this family. This observation belongs to the earlier argument. The numerical work consists of attaining a specific height and ruling out earlier ones. Since $L$ divides a known prime-power period, it suffices to exclude the preceding power of $p$.

| Width | Full size | Height attained | Previous power excluded | Proof guide |
| ---: | ---: | ---: | ---: | --- |
| 81 | 162 | $3^{10}=59\,049$ | $3^9=19\,683$ | [Direction counts](notes/ternary-four.md) |
| 243 | 486 | $3^{12}=531\,441$ | $3^{11}=177\,147$ | [Exceptional residue class](notes/ternary-five.md) |
| 343 | 686 | $7^7=823\,543$ | $7^6=117\,649$ | [Digit descent and construction](../graph-work/prime-cubes.md) |

At 81 and 243 the new exclusions in this release match available constructions. At 343 the [lower bound for repeated odd primes](../TorusOddPowers.lean) already excluded $7^6$ when the cube construction was developed here. The construction also improved the general upper exponent from eight to seven. This distinguishes the two proof obligations from a claim that one particular step was first in the literature.

The case $125=5^3$ is informative even though all entries coincide. A construction yields the upper bound. [Excluding $5^7$](../graph-work/all-prime-cubes.md) is what establishes minimality. At $729=3^6$, the [current proof](../proofs/Geometry/TorusFiveArborNineTimes.lean) gives two possibilities. Neither is listed as a solved value.

For odd squares the exponent five is already the upper exponent from $U$. The [strict bound at height $p^4$](../TorusOddPowers.lean) supplies the other direction. At primes $p\ge7$ the [two-digit construction](../graph-work/prime-cubes.md) lowers the cube upper exponent from eight to seven. For two distinct primes, see the [threshold comparison](../graph-work/literature-comparison.md#where-the-sharp-result-enters) and [extension to large products](notes/products.md). The comparison of values alone cannot establish priority for a theorem or proof.

## Squares, rectangles and different geometries

* [Kurz, Tables 1 and 3](https://arxiv.org/pdf/1401.4333#page=9) gives $\tau(9,9)=9$ and $\tau(16,16)=14$. The [seven-column theorem](notes/square-nine.md) limits the number of occupied columns, allowing repeated heights. A subset of a permutation would impose a second restriction on heights. The [proof at 16](notes/sixteen.md) is an alternative proof of a known value.
* [Ku and Wong (2018), abstract](https://link.springer.com/article/10.1007/s00373-018-1878-8) gives a higher-dimensional bound and a nonattainment result on equal prime-power sides, with the binary exception. Our lower-divisor proof needs unequal rectangles such as $p^a$ by $p^{2a}$. Only the public abstract was used for this comparison.
* [OEIS A400437](https://oeis.org/A400437) records a lower bound of 20 at side 27. The [Lean result](../proofs/Lifts/TorusFiveArborPlateTwenty.lean) gives $20\le\tau(27,27)\le21$. The lower bound is not presented as a discovery. We have no proof selecting one of the two values.
* [Kiermaier and Kohnert, Table 1](https://arxiv.org/pdf/1503.02932#page=6) list a 21-point construction over $\mathbb Z/27$ in a **projective** Hjelmslev plane. It would take an additional argument to put a configuration of that size into the required affine chart. The distinction can change the answer. At 25, [Kiermaier, Koch and Kurz](https://doi.org/10.3934/amc.2011.5.287) give projective size 21 and affine size 20. The [2024 tables of Honold, Kiermaier and Landjev](https://arxiv.org/abs/2409.02099) concern projective planes over rings of nilpotency index two with tabulated cardinalities through 25.
* [Zarzuelo Urdiales (2026), archive description](https://doi.org/10.5281/zenodo.23629859) studies selected supports arising from quadratic constructions and Chinese remaindering. These support-specific certificates answer a different optimization question. Likewise [the 2026 checkerboard paper](https://arxiv.org/abs/2605.09215) constrains points on an ordinary grid.
* The [October 2026 rStation manuscript on periodic grid supports, Section 1](https://rstation.ai/problems/no_three_in_line/papers/9/v1) studies representatives in a square of integers. Its period describes the candidate support. Our period describes how the maximum changes with the height, and the forbidden lines wrap around both coordinates.

## An earlier two-versus-three distinction

The [comparison of the counting equations](counting-precedents.md) identifies a direct precedent outside discrete geometry. [Short and Barrett, Theorem 2 and its proof](https://arxiv.org/pdf/0909.2601#page=6) give a subtraction argument that yields a split for lists at a product of two distinct primes. [Baumeler, Feix and Wolf, Figure 3](https://arxiv.org/pdf/1403.7333#page=4) and [Baumeler and Wolf, Figure 12](https://arxiv.org/pdf/1507.01714#page=12) give the binary example behind a three-factor obstruction for lists. [Eftaxias, Weilenmann and Colbeck (2023)](https://doi.org/10.1103/PhysRevA.108.062212) discuss the same class of normalized arrays in their work on measurements.

These arguments account for part of the list theorem after translating the variables. Our comparison shows the translation explicitly. The [Lean proof](../proofs/Lifts/TorusFiveArborDoubleLaw.lean) treats the additional congruences at prime powers and realizes counterexamples as full torus caps at some height for every width with three or more distinct prime factors. Those geometric conditions are essential to the classification as stated. We make no priority claim for the abstract two-versus-three distinction.

## Methods with independent predecessors

* **Counting.** [Liu, Tran and Yoshinaga, Theorem 5.4](https://arxiv.org/pdf/1707.04551#page=17) counts the complement of an arrangement in a finite abelian group. Taking the primitive triple relations and the torus group gives the general setting of [the determinant sum](../TorusCount.lean). The project derives the specialization directly.
* **Arcs.** [Ball and Lavrauw, Theorem 1](https://arxiv.org/pdf/1705.10940#page=2), the classical conic description of an odd-field oval, and Bézout give an alternative route to the [overlap bound](../TorusOverlap.lean). Over a prime field the theorem’s auxiliary degree is at most $t+1$ for an arc of size $p+2-t$ when $1\le t<p$. For $t=1$ the arc is itself an oval. For $t\ge2$ the extra condition in their second case reduces to $t+2\le(t+2)(t+1)/2$. For a nonconic arc, at least one of the two curves omits the oval’s conic as a component, which bounds the intersection by $2(t+1)$. For an arc on a distinct irreducible conic the bound is four. The trivial small cases also follow from the size of the arc. The proof here uses interpolation. This comparison addresses the geometric input. The least-period argument needs further steps.
* **Distribution.** [Hardy and Ramanujan](https://ramanujan.sirinudi.org/Volumes/published/ram35.html) study the normal number of prime factors. [Hildebrand and Tenenbaum](https://tenenb.perso.math.cnrs.fr/PPP/pi_k%28x%29.pdf) study integers with a prescribed number of distinct prime factors. The extra step for [period growth](notes/typical-widths.md) is geometric. One large prime can force a separate large factor at each of many small primes. See also the [tail estimate](notes/surge.md) for its precise range.
* **Extension and completion.** [Karasev and Petrov, Theorem 4](https://arxiv.org/pdf/1005.1177#page=4) provides background for extracting coefficients on finite grids. The [bundle equations](notes/bundle-means.md) apply an interpolation argument to missing sums. The [completion proof](notes/bell-positions.md) borrows the idea of comparing deterministic assignments from Bell inequalities. It is an elementary result about counts of points and carries no physical claim.

## Search record and limitations

Searches combined torus, toric grid, cap, arc, cyclic subgroup, Hjelmslev plane, periodicity, least period, prime power and the numerical widths in the results table. We checked arXiv, Crossref, journal pages, conference material, Zenodo, OEIS and open web results. For the title search see the [Crossref query](https://api.crossref.org/works?query.title=no-three-in-line%20torus&rows=25). We followed references in the main papers and screened the citing works indexed by OpenAlex. The counts below are a snapshot. A paper can occur in more than one list.

| Reference in OpenAlex | Citing works screened |
| --- | ---: |
| [Misiak et al.](https://openalex.org/W1909173438) | 23 |
| [Stępień and L. Szymaszkiewicz](https://openalex.org/W2754860601) | 3 |
| [Skotnica](https://openalex.org/W2914812445) | 7 |
| [Stępień](https://openalex.org/W3040136537) | 0 |
| [Henriksson, tp2](https://openalex.org/W7248860006) | 0 |

Many concerned graph distances or planar grids. Relevant matches were checked by their statements where available.

Coverage is incomplete. Citation indexes can miss recent deposits, alternate titles, unpublished theses and work in languages other than English. A search result or a program run is not an independent mathematical review. For a possible overlap, please give the source, theorem or page, the definition of a line, the range of moduli and whether the result proves attainment, a period or minimality.
