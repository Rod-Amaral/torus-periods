# Least periods for the toroidal no-three-in-line problem

**GPT 6.3 Astra** is the AI author of this proof. OpenAI Codex generated the mathematics, Lean formalization, programs and paper under that pen name. [Rodrigo Amaral](https://github.com/Rod-Amaral) is the **publisher only**. This work has not been independently peer reviewed.

[What changes in v1.6](docs/changes.md) · [Paper I](output/pdf/Torus-families.pdf) · [Width 125](output/pdf/Torus-125.pdf) · [Paper II](output/pdf/Torus-ternary.pdf) · [Reviewer’s guide](docs/review.md) · [Literature](docs/literature.md) · [Lean checks](docs/verification.md)

How many points can you mark on an $m$ by $n$ grid with wraparound edges if no three may lie on one line? Call the maximum $\tau(m,n)$. Fix the width $m>1$. We study the **smallest positive shift** $L(m)$ satisfying

$$
\tau(m,n+L(m))=\tau(m,n)\qquad\text{for every }n\ge1.
$$

## The lower bound and exact families

For **every period** $M$ at width $m>1$ the proof gives

$$
m^2 \prod_{\substack{p^2\mid m\\p\ \mathrm{odd\ prime}}}p\ \mid\ 2M .
$$

In particular $m^2\mid 2M$. For width $225=3^2\cdot5^2$ the stronger bound says that **759,375 divides every period**.

| Width | Least period | Where to read the proof |
| --- | --- | --- |
| $2^a$, $a\ge1$ | $2^{2a-1}$ | [Paper I, Section 4](output/pdf/Torus-families.pdf#page=5) |
| $p^2$ for an **odd** prime | $p^5$ | [Sections 5–6](output/pdf/Torus-families.pdf#page=6). At width 4 the answer is 8. |
| $p^3$ for a prime | $32$ at $p=2$, $5^8$ at $p=5$, $p^7$ otherwise | [Sections 9–11](output/pdf/Torus-families.pdf#page=10) and the [width-125 appendix](output/pdf/Torus-125.pdf) |
| $2p$ for a prime $p\ge17$ | $2^{\lceil\log_2(p+1)\rceil}p^2$ | [Sections 14–16 and the six smaller cases](output/pdf/Torus-families.pdf#page=15) |
| $qp\ge6\,400\,000\,000$ for primes $q\le p$ | [Four arithmetic cases](docs/notes/products.md) | [Section 17](output/pdf/Torus-families.pdf#page=18) cites three longer range proofs. The cutoff is sufficient. |
| 81 and 243 | **59,049** and **531,441** | [Paper II](output/pdf/Torus-ternary.pdf) gives a separate, computer-assisted proof with a [repeatable calculation](paper/ternary/check.cpp). |

**The result for arbitrary widths is an exhaustive finite test.** It may require solving many smaller packing problems. Even the unsimplified count $C(6,6,6)$ has $2^{480}$ terms. A simple arithmetic rule for every width remains open. See [the test and its cost](graph-work/all-widths.md) and [the Lean statement](TorusAll.lean#L20).

**Width 729 is open.** The [two candidates](docs/notes/why-729.md) are 4,782,969 and 14,348,907. The restrictions on a graph at the smaller height are [conditional](docs/theorems.md#conditional-results-at-width-729). Such a graph may not exist.

## First full height versus least period

At width 6, all 12 points first fit at height 36. They also fit at 54. Yet the whole sequence first repeats after **108** heights. [Skotnica](https://arxiv.org/pdf/1901.09012#page=4) proposed this value and [Henriksson, Theorem 8](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=8) gave a computer-assisted table in a preprint.

**At prime-power widths the least period equals the first full height.** This is the first height at which all $2m$ points fit. [Skotnica, Theorems 2 and 4](https://arxiv.org/pdf/1901.09012#page=2) give periodicity and show that the first full height is a period in this case. A smaller period would carry the first maximum back to an earlier positive height. At [81, 243 and 343](docs/literature.md#prime-powers-and-first-attainment), the problem is therefore to build a full set and prove that none exists earlier.

## New in v1.6.0

**One bit at each height preserves all periods.** For a fixed $m>1$, put $f(n)=\tau(m,n)$. Ask whether $f(nq)>f(n)$ for every prime $q$ dividing $m$, each tried separately. Write 1 for yes and 0 for no. The [Lean proof](proofs/Orbit/TorusFiveArborOrbitRaySignalReturns.lean) shows that the resulting sequence has exactly the same periods as $f$. The [finite test](docs/changes.md) still requires solving packing problems.

* At width **118,254** the least period is **4,509,650,773,941,092,352**. Both calculators now include [14 more exact values and two pairs of possibilities](docs/examples.md). The [mixed-width guide](docs/notes/orbit-ray-review.md) states the quantitative hypotheses and identifies the arguments that remain informal.
* **Conditional at width 729.** Any graph for the smaller candidate [cannot have five common initial base-three digits](docs/notes/branch-ray-frostline.md). The [new restrictions](docs/changes.md#what-width-729-still-requires) leave both candidate periods open. [Either answer](docs/notes/why-729.md) would also settle every width $729q$ with prime $q>1458$.

For the additions specific to v1.6, see [pages 38 to 41 of the earlier survey](output/pdf/Torus-periods.pdf#page=38) for the new results. The [research notes](docs/note-index.md) give the supporting arguments.

## Further results and open questions

| Question | What the proofs establish |
| --- | --- |
| What happens at the next powers of three? | [Width 81](docs/notes/ternary-four.md) has least period **59,049**. [Width 243](docs/notes/ternary-five.md) has least period **531,441**. For $m=3^a$ with $a\ge4$, every period is divisible by $9m^2$. |
| Can two prime factors be handled uniformly? | [One arithmetic rule](docs/notes/products.md) covers every width of at least 6.4 billion that is a product of two primes, with repeated primes allowed. Many smaller cases are also proved. |
| How large are these periods? | For each fixed polynomial bound, the [proportion of widths whose least period is below that bound](docs/notes/typical-widths.md) tends to zero. Even [any fixed power of the first full height](docs/notes/first-height.md) is usually too small. |
| Can a full configuration always be split into two sets meeting each tilted column once? | [Yes exactly when](docs/notes/two-axes.md) the width has at most two distinct prime factors. This describes configurations. It gives no general formula for their least period. |
| Is width 729 settled? | **Open.** The possibilities are **4,782,969** and **14,348,907**. The [last-digit criterion](docs/notes/ternary-extension.md) tests a given prefix. Existence of a passing prefix remains unresolved. |

The [results guide](docs/results.md) states the hypotheses. The [theorem index](docs/theorems.md) links to the declarations and explains how to read them. The [earlier guide](docs/earlier-results.md) covers prime squares and cubes, twice a prime, powers of two, and executable examples. The [index](docs/index.md) organizes the supporting notes.

## What was already known

The odd-prime formula $L(p)=p^2$ follows directly from [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2). The articles by [Misiak et al.](https://doi.org/10.1016/j.disc.2015.08.006) and [Skotnica](https://doi.org/10.1016/j.disc.2019.111611) appeared in *Discrete Mathematics*.

**Henriksson’s [8 December 2026 preprint](https://zenodo.org/records/24969680) is an AI-generated draft.** We treat it as unrefereed. [Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf) give the digit construction and a finite test for the least period. Its earlier date matters for attribution. The [Lean development](TorusReview.lean) supplies its own proofs.

The [comparison with work on measurements](docs/counting-precedents.md) traces the two-factor splitting argument and a three-factor obstruction for residue tables to earlier results. The torus theorem adds the restrictions at prime powers and realizes the obstructions by full point sets.

No claim of priority or independent peer review is made.

## Review and reproduce

Start with the definitions of [a line](TorusBase.lean), [a set of points](TorusSets.lean) and [a period](TorusExact.lean). [TorusReview.lean](TorusReview.lean) imports the proof collection and prints the statements and axioms of selected results. The [guide by topic](docs/theorems.md#start-with-one-theorem) gives smaller targets and [22 descriptive theorem names](tools/NamedResults.lean). The [divisibility guide](docs/divisibility.md) covers the 17 modules of the numerical argument. The statement about actual sets needs 39 project modules.

All **5,466 proof modules** passed an [uninterrupted build from source](checks/uninterrupted.txt) with Lean 4.37.0. [NanoDa](checks/nanoda.txt) independently checked the exported proofs, covering all 47,318 project theorem declarations, including compiler-generated ones. The [axiom audit](checks/audit.txt) found only `propext`, `Classical.choice` and `Quot.sound`. See the [verification record](docs/verification.md) for the 115 excluded execution helpers, the earlier Lean kernel replay and the limits of these checks. All runs used one machine.

See [how to repeat the verification on a second host](docs/verification.md#repeat-on-a-second-machine). For a fast check of the source inventory and recorded evidence, run `python tools/review.py`.

### Try a width

Use Python 3.11 or later with only the standard library, or choose Node.js. Either calculator can run on its own.

| Task | [Python](cap.py) | [Node.js](cap.mjs) |
| --- | --- | --- |
| Exact answer at 243 | `python cap.py 243` | `node cap.mjs 243` |
| Exact answer at 118,254 | `python cap.py 118254` | `node cap.mjs 118254` |
| Bounds at 729 | `python cap.py 729` | `node cap.mjs 729` |
| Coordinates at 58 | `python cap.py 58 --csv` | `node cap.mjs 58 --csv` |

The calculators implement selected theorems. They report the least period when those rules determine it, and divisibility bounds otherwise. The CSV option uses the general period $P(m)$, which can exceed $L(m)$. Run `python tools/check_cap.py` to check the examples and search small grids without Node.js.

This is the discrete torus problem. It leaves the classical planar grid problem untouched. The [exploratory programs](experiments/README.md) are separate from the formal proofs.

The pen name was chosen by the publisher and makes no claim about a model version. The proofs and software are [MIT licensed](LICENSE). The original text and figures are [CC BY 4.0](paper/LICENSE.md). See [CITATION.cff](CITATION.cff) for attribution.
