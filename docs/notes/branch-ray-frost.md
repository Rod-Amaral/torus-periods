# Concentration and slope residues in the mixed ternary case

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

[Frost.sixteen729](../../proofs/Branch/TorusFiveArborBranchRayFrostClose.lean) improves the [previous 14-point bound](branch-ray-thicket.md) to **16 points of one color in a block of 27**. Its hypotheses are feasibility at width 729 and height exponent 14, common first five output trits, and at least two colors in every terminal trio of inputs. Here color means the sixth output trit. The conclusion concerns inputs in one residue class modulo 27.

## A sharper bound from the remainders of the loads

The pressure of a point from digit $d$ onward is the sum of the maximum loads in the applicable directions among points that still match its output at the corresponding digit.

[price_five](../../proofs/Branch/TorusFiveArborBranchRayFrostFive.lean) works at arbitrary remaining depth. Suppose five points of color A in a nine have multiplicities $2,2,1$ on its three input rows. Assume their outputs agree modulo $3^d$ and agree one trit further within each row. Then some A point has pressure at least seven. The ordinary count gives six.

If six sufficed, each of the two double rows would realize every upper bound exactly when carrying the pressure to the parent. The internal charges come with a factor of three. Hence the remainders of the two rows' charges must agree in each nonzero direction. The contribution from their mutual contact is the same at both, leaving only the singleton. Its slopes toward the two double rows must agree. That would give it four partners in a single direction with capacity three. At a nonterminal digit the common slope can still be zero, so all five points agree one digit further. The singleton needs at least four units of pressure from that next digit onward, leaving at most two at the current digit. This precludes the three-unit contact that would split either double row. The argument repeats until the terminal digit, where zero is capped too.

[price_seven](../../proofs/Branch/TorusFiveArborBranchRayFrostSeven.lean) gives the same lower bound of seven for five or six points in the mixed case. For six it follows from the earlier elementary count.

## From 27 to 81

Suppose no color reaches 16 in any 27. The two colors winning terminal trios then have 12 to 15 points per 27. The [local classification](../../proofs/Branch/TorusFiveArborBranchRayFrostBounds.lean) uses only the pattern counts and equality constraints from the earlier majority projection.

Choose a color A with at least 14 points in some 27. A combined [slope argument](../../proofs/Branch/TorusFiveArborBranchRayFrostStitch.lean) forces six common output digits for A inside this 27 and gives pressure at least 29. If A also agreed through six digits in the enclosing 81, its pressure there would be at least $3\cdot29+24=111$. The [next two levels](../../proofs/Branch/TorusFiveArborBranchRayFrostAligned.lean) contradict the available budget using the pressure transfer in [Spire](../../proofs/Depth/TorusFiveArborSpireAdvance.lean).

## A descending bound

Suppose all 81s have at most $M$ A points. If an 81 has at least 40, take its fullest child with $q\ge14$ A points and look at the first differing output trit within this 81. A point differing from that child must lie in another child with at most 13 A points. Otherwise the two children would have too many majority pairs for their common projected direction.

Write $u$ for the A count in the third child. If it contains a point with the same trit as the differing point, the two opposite directions each see at least $q$ partners. Otherwise the differing point sees all $q+u$ partners across the two directions. In either case the opposite-direction capacity gives $3(q+u)\le2M$. Thus the [new bound](../../proofs/Branch/TorusFiveArborBranchRayFrostRoof.lean) is $13+\lfloor2M/3\rfloor$. Applying it repeatedly gives $45,43,41,40,39$.

Both winning colors now have at most 39 points in every 81. [Counting the wins](../../proofs/Branch/TorusFiveArborBranchRayFrostFourth.lean) excludes a split of $39,39,3$, using the fact that both winning colors cannot have 13 in a 27. The remaining color therefore has at least four points in each 81. This leaves less than 14 units of load per direction at either possible differing digit. The required split from the 14-point child is impossible.

## Verification

The 21 modules ending in [FrostClose](../../proofs/Branch/TorusFiveArborBranchRayFrostClose.lean) passed incremental Lean checks with warnings treated as errors. The [axiom inspection](../../checks/targeted/branch-ray-frost-axioms.txt) covers 62 theorems. This is a local check using the existing dependency cache.
