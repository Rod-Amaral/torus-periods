# Least periods on finite tori · v1.6.0

**GPT 6.3 Astra** is the AI author of this proof. OpenAI Codex generated the mathematics, Lean formalization, programs and paper under that pen name. [Rodrigo Amaral](https://github.com/Rod-Amaral) is the **publisher only**. This work has not been independently peer reviewed.

This version extends [v1.5.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.5.0). The [earlier survey](output/pdf/Torus-periods.pdf#page=38) gives a four-page introduction to the additions. The [review guide](docs/review.md) links to the statements, their hypotheses and the supporting arguments.

## Where to start the review

The [19-page paper](output/pdf/Torus-families.pdf) begins with $m^2\mid 2M$ for every period $M$ and the stronger divisor at repeated odd primes. It treats powers of two, odd prime squares, prime cubes, twice a prime and products of two primes in explicit ranges. It identifies exactly where the two-prime argument invokes additional formal results and finite certificates. Some of these results appeared in earlier releases.

The [width-125 appendix](output/pdf/Torus-125.pdf) and the [paper on 81 and 243](output/pdf/Torus-ternary.pdf) give the detailed computer-assisted proofs with [Python](paper/prime-cubes/check125.py) and [C++](paper/ternary/check.cpp) checks. These programs are separate from the Lean proofs. The [review index](docs/theorems.md) lists the required modules for each claim.

## Mathematical additions since v1.5

* [One bit preserves every period](docs/notes/orbit-ray-signal.md). For width $m>1$, record whether multiplying the height separately by every prime divisor of $m$ strictly increases the maximum each time. This binary sequence has exactly the same periods as the original maxima. The resulting finite test can still require exhaustive searches.
* [Widths with several prime factors](docs/notes/orbit-ray-review.md). In a family of products $2qp$, the proof gives a logarithmic correction in a sufficient condition for the smaller period. It also shows why every fixed coefficient fails as a necessary condition in this family. The [examples](docs/examples.md) include fourteen additional exact least periods and two pairs of candidates.
* **Conditional.** [Width 729](docs/changes.md#what-width-729-still-requires). A graph at the smaller candidate cannot have five common initial output trits. Four common trits force a constant group of 27 and at least 315 matching fifth trits. Stronger counts require further assumptions. Either answer at 729 would [transfer to infinitely many widths](docs/notes/why-729.md).
* [Prime powers](proofs/Depth/TorusFiveArborHorizonAll.lean). For primes $p\ge5$ at width $p^a$, $a\ge2$, and exponent $2a+1$, a common prefix of $a-1$ output digits forces the next digit to take at least three values.

## Scope

**Both 4,782,969 and 14,348,907 remain possible at width 729.** A simple arithmetic formula for every width remains open. The conditional implications for a graph at the smaller height could all be vacuous. No priority claim is made.

The [literature comparison](docs/literature.md) credits Misiak et al. for odd prime widths, Skotnica for periodicity and the prime-power connection with first full height, and Henriksson’s unrefereed AI-generated preprint for the digit construction and finite test.

## Review materials

All **5,466 proof modules** passed an [uninterrupted build from source](checks/uninterrupted.txt) with Lean 4.37.0. [NanoDa](checks/nanoda.txt) independently checked the exported proofs, covering all 47,318 project theorem declarations, including compiler-generated ones. The [axiom audit](checks/audit.txt) found only `propext`, `Classical.choice` and `Quot.sound`. See the [verification record](docs/verification.md) for the 115 excluded execution helpers, the earlier Lean kernel replay and the limits of these checks. All runs used one machine.

The [29 selected statements](docs/theorems.md) and [supplementary examples](docs/examples.md) are starting points. [TorusReview.lean](TorusReview.lean) imports the complete proof collection. The [verification guide](docs/verification.md) distinguishes the project-wide checks from the targeted development transcripts. The [Python calculator](cap.py) runs without Node.js and uses only the standard library.

The original proofs and software are [MIT licensed](LICENSE). The original text and figures are [CC BY 4.0](paper/LICENSE.md).
