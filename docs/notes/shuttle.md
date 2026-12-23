# When all slope extensions are occupied

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## The result

Suppose a compatible graph for width 729 and height exponent 14 has its first five output trits fixed. Use the next trit as the color. Group the inputs first by residue modulo 3, then modulo 9. **If a group of 81 uses just two colors, both occur between 28 and 53 times, and every trio in it splits two to one.** A trio fixes the residue modulo 243. This is `Shuttle.binary81`.

## The idea behind the proof

Fix an anchor in one input row and look in a nonzero direction at partners in the other two rows. If there are as many partners as available slopes, every allowed slope occurs exactly once. This uses the no-three-in-line property. The row containing a partner therefore labels each slope.

Suppose we can move the anchor at every finer input scale within its own color, preserving one more output trit than the slope test needs. Start with the finest slope precision and descend. At each step a slope has three extensions. Moving the anchor translates their indices in the field of three elements. The translations differ for the two possible partner rows, since the two input differences have opposite residues. If the three labels were mixed, the translated sets would overlap. A nonzero translation cycles the three elements, so only a constant labeling can survive. At the coarsest precision all partners must come from one row. See `one_row`.

When both directions are full, the required extra agreement follows from the capacity bound. A partner in the anchor's own cell using either direction would exceed capacity. Peers at every scale let us propagate the agreement. This gives `full_sides`.

## How this applies to 81

The counting argument `reach` finds a suitable anchor among more than 27 points of a color when the trios split. The budget bound `price81` and the earlier result in [Shoal](shoal.md) force more than 27 of each color under the two-direction hypotheses. If a direction were missing, the neighboring groups would themselves be restricted to two colors. A color confined to a single group then sees both directions full, with partners from both rows. The slope argument rules this out. See `both81` and `binary81`.

## Verification

The 16 local modules from `TorusFiveArborShuttleCover.lean` through [ShuttleBinary](../../proofs/Depth/TorusFiveArborShuttleBinary.lean) passed targeted Lean checks with warnings as errors. [Axiom report](../../checks/targeted/shuttle-axioms.txt) for 34 named theorems. This analysis is conditional on the five fixed trits. The full width-729 problem remains open.
