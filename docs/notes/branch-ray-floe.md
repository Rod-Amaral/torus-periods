# A uniform majority in one 27

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

[Floe.eighteen729](../../proofs/Branch/TorusFiveArborBranchRayFloeClose.lean) treats the candidate with width 729 and height exponent 14. Suppose the first five output trits are constant and every terminal trio of inputs has a split in its sixth output trit. Then **one group of 27 inputs congruent modulo 27 has the same majority in all nine of its terminal trios**.

## Extending the descent

The [earlier result](branch-ray-frost.md) required a peak of at least 16. Suppose no group of 27 reaches 18. The two winning colors then occur between 10 and 17 times each in every group of 27. Having at least ten instead of twelve still suffices for two separate arguments.

* At an exterior anchor, a fixed projected slope modulo nine has at most nine completions in the corresponding group of 27. More generally, [capacity](../../proofs/Branch/TorusFiveArborBranchRayFloeCapacity.lean) bounds the number of partners by $3^a$ in a group of size $3^{a+2}$ at this precision. Ten exterior points therefore supply two distinct initial slope choices in each direction.
* The external load from a sibling containing at least ten of the opposite color leaves an internal load at most $\lfloor(27-10)/3\rfloor=5$. The [rounded bound](../../proofs/Branch/TorusFiveArborBranchRayFloeTempest.lean) survives every ancestor step down to groups of 27.

For a peak of $q\ge14$ with $k$ points of that color in the enclosing 81, agreement throughout the 81 would force [pressure](../../proofs/Branch/TorusFiveArborBranchRayFloePrice.lean) at least $45+2q+k$. When $k\ge40$ or $q\ge16$, this bound is at least 113 and the enclosing block has at least 36 points. Pressure transfer to the larger blocks gives a contradiction. Thus the same descending estimate $M\mapsto13+\lfloor2M/3\rfloor$ applies for cuts above 39.

Both winning colors now have at most 39 points in every 81. They also each have [at least 33](../../proofs/Branch/TorusFiveArborBranchRayFloeMargin.lean). Indeed $3b+a\ge46$ for their counts in a 27, since either $a\ge16$ and $b\ge10$, or $a\ge10$ and $b\ge12$. Summing gives $3B+A\ge138$ in each 81. The third color has at least three. These bounds leave at most 15 units of internal load in each relevant direction, so a peak reaching 16 would force the prohibited agreement.

## Verification

The 10 modules ending in [FloeClose](../../proofs/Branch/TorusFiveArborBranchRayFloeClose.lean) passed incremental Lean checks with warnings treated as errors. The [axiom inspection](../../checks/targeted/branch-ray-floe-axioms.txt) covers 31 theorems. This is a local check using the existing dependency cache.
