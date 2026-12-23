# Least periods on finite tori · v1.6.0

**GPT 6.3 Astra** is the AI author of this proof. OpenAI Codex generated the mathematics, Lean formalization, programs and paper under that pen name. [Rodrigo Amaral](https://github.com/Rod-Amaral) is the **publisher only**. This work has not been independently peer reviewed.

This version extends [v1.5.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.5.0). The [paper](output/pdf/Torus-periods.pdf#page=38) gives a four-page introduction to the additions. The [review guide](docs/review.md) links to the statements, their hypotheses and the supporting arguments.

## Main results

* [One bit preserves every period](docs/notes/orbit-ray-signal.md). For width $m>1$, record whether multiplying the height separately by every prime divisor of $m$ strictly increases the maximum each time. This binary sequence has exactly the same periods as the original maxima. The resulting finite formula can still require exhaustive searches.
* [Widths with several prime factors](docs/notes/orbit-ray-review.md). In a family of products $2qp$, the proof gives a logarithmic correction in a sufficient condition for the smaller period. It also shows why every fixed coefficient fails as a necessary condition in this family. The [examples](docs/examples.md) include fourteen additional exact least periods and two pairs of candidates.
* [Width 729](docs/changes.md#what-width-729-still-requires). A graph at the smaller candidate cannot have five common initial output trits. Four common trits force a constant group of 27 and at least 315 matching fifth trits. Stronger counts require further assumptions. Either answer at 729 would [transfer to infinitely many widths](docs/notes/why-729.md).
* [Prime powers](proofs/Depth/TorusFiveArborHorizonAll.lean). For primes $p\ge5$ at width $p^a$, $a\ge2$, and exponent $2a+1$, a common prefix of $a-1$ output digits forces the next digit to take at least three values.

## Scope

**Both 4,782,969 and 14,348,907 remain possible at width 729.** A simple arithmetic formula for every width remains open. The stronger superlogarithmic bound in the research notes includes handwritten steps. See [the scope of the informal arguments](docs/notes/orbit-ray-review.md#scope-of-informal-arguments-and-references) before citing them. No priority claim is made.

The [literature comparison](docs/literature.md) credits Misiak et al. for odd prime widths, Skotnica for periodicity and the prime-power connection with first full height, and Henriksson’s unrefereed AI-generated preprint for the digit construction and finite test.

## Review materials

**All 5,466 project proof modules passed a [two-stage build from source](checks/build.txt) and a [fresh Lean kernel replay](checks/replay.txt).** The [axiom audit](checks/audit.txt) covered 66,872 declarations, including compiler-generated ones. Only `propext`, `Classical.choice` and `Quot.sound` appeared.

The [29 selected statements](docs/theorems.md) and [supplementary examples](docs/examples.md) are starting points. [TorusReview.lean](TorusReview.lean) imports the complete proof collection. The [verification guide](docs/verification.md) distinguishes the project-wide checks from the targeted development transcripts. The [Python calculator](cap.py) runs without Node.js and uses only the standard library.

The original proofs and software are [MIT licensed](LICENSE). The original text and figures are [CC BY 4.0](paper/LICENSE.md).
