# Width 81 and a direction capacity test

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> Research history. The [complete proof at 81](ternary-four.md) supersedes the earlier open cases. The [next two powers](full-proof-status.md) have separate results.

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

**Historical status.** Before the [Lean proof at 81](ternary-four.md), the two candidates were $3^9=19\,683$ and $3^{10}=59\,049$. Two versions of a C++ search found no assignment satisfying a necessary condition at exponent nine. This supports the value **59,049**. The versions share code. An error in the search or its reductions could affect both runs. The exclusion at exponent nine is **open in Lean**.

## What Lean verifies

In the [compatible graph formulation](two-digit-threshold.md), the hypothetical graph at exponent nine can be written as $(x,3z(x))$ with $0\le x<81$ and $0\le z(x)<3^8$. Index digits from zero starting with the units digit.

For a pair of different inputs, write $h$ for the index of the first differing input digit. The first differing output digit has index $t\ge h$ if it exists. Charge a weight $3^h$ at **both** endpoints.

* If $t\le h+4$, the charge goes to $(t-h,r)$, where $r$ is the ratio of the two digit differences in $\mathbb F_3$, output divided by input.
* If the outputs agree through digit $h+4$ inclusive, the charge goes to $(4,0)$.

Each of the eleven possible classes has capacity **27 at each input**. For nonzero $r$ this is the usual direction bound. To include $(4,0)$, [shear](../../proofs/Factors/TorusFivePeakTilt.lean) the graph by adding $3^4x$ to $z$. This is allowed because adding $3^5x$ to the height is well defined modulo $3^9$ on inputs modulo $3^4$. The zero class at level four is now a nonzero class. See [the necessary conditions](../../proofs/Factors/TorusFivePeakSlots.lean).

The [theorem for 81](../../proofs/Factors/TorusFivePeakFour.lean) takes the hypothesis that no compatible assignment satisfies all these capacity tests. It then proves both that 59,049 is the least period and that it divides every period. No conclusion in the other Lean results depends on assuming this exclusion. The C++ code is outside the proof.

## What the search does

The search reveals output digits one at a time. Within a group with $j$ shared input digits and $t$ shared output digits, it keeps the number of inputs in each last triple (fixed first three input digits) and the charges already made there. These charges are common to all remaining members of a last triple in that group. A split assigns the next output digit, called the color.

Within each of the three input branches, possible splits are computed recursively. For pairs from different branches the input order is exactly $j$. Their charges depend only on the colors and the populations in each branch. If $t<j$, compatibility forces a common color. At $t=j+4$, even equal colors in different branches incur the final zero charge. Once $t>j+4$ the branches can be treated separately. The three color groups can also be treated separately after the charges for the current split have been applied.

At a last triple the weight of an internal pair is 27, so its entire class must be free. Three distinct colors give an affine permutation of $\mathbb F_3$ and overload one direction. For a split into two and one the two nonzero directions must both be free and the remaining pair needs an available later direction or the final zero class. For a pair alone one free direction suffices, as its members can be assigned either way round. The states forget the positions within a last triple.

The root has two cases. A nonconstant first digit must use a repeated value and a singleton branch. Translate the input digits cyclically and recode the outputs by translation and sign to put the singleton last with color one and the other branches at zero. The test only retains the latter two branches with their charges from the singleton branch. A constant first digit leaves all 81 inputs for the next step.

## Search reductions to audit

* Cyclic shifts of a digit inside a fixed prefix preserve first differences at that digit. They allow comparison of equivalent states. A common shift of the next output color also leaves differences unchanged.
* Inside an input branch all future charges have a common power of three as a factor. A cached feasibility query may round earlier loads up to the next multiple of that power, since 27 is divisible by it. Queries that still need to join other branches must retain precision for those charges.
* At output index three the large joins are grouped by their three color counts. Additional charges arriving at one input branch are constant within a color. The branch is tested on its own with these charges before combining it with the others. At output index four the search stores which incoming triples of charges a branch can accept.
* The first version uses additional tests for remaining capacity and feasibility on subsets. The control run omits several of these shortcuts and changes the search order. It retains shared state representations, the grouping method, and the final-level computation.

## Reproducing the exploratory runs

Compile [full81.cpp](../../experiments/full81.cpp) and [control81.cpp](../../experiments/control81.cpp) using GNU C++ in C++20 mode. These commands are for PowerShell in the extracted directory.

~~~powershell
g++.exe -std=c++20 -O3 -march=native full81.cpp -o full81.exe
g++.exe -std=c++20 -O3 -march=native control81.cpp -o control81.exe
.\full81.exe 400000000 1 1
.\full81.exe 400000000 1 0
.\control81.exe 700000000 1 1
.\control81.exe 700000000 1 0
~~~

Each completed run must print `start 1 survived 0` for the exclusion to agree. Check the output as well as the exit status. The first parameter sets an operation limit. An interrupted or exhausted run is inconclusive.

| Program | Varying first digit | Fixed first digit |
| --- | --- | --- |
| Full | [log](../../experiments/full81active.log) | [log](../../experiments/full81flat.log) |
| Control | [log](../../experiments/control81active.log) | [log](../../experiments/control81flat.log) |

The code is under the [MIT license](../../LICENSE). These notes are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
