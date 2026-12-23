# A group of 243 with at least two matching exterior digits

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Statement

Let `Feasible 3 6 14 z` hold. The first four output trits are fixed and the fifth is (f). Suppose a group of 243 inputs, defined by fixing the first input trit, has (f=A) throughout. If among the inputs outside this group with (f=A) the sixth output trit takes at least two values, then **at least 675 of the 729 inputs have (f=A)**. In particular this follows whenever two groups of 243 are entirely (A). These are `Guyot.varies` and `Guyot.pair`.

## Argument

Write (g) for the sixth trit inside the constant group. Suppose fewer than 675 inputs have fifth trit (A). At most two exterior cells, indexed by input row and color different from (A), are nonempty by `Grotto.peer`. One then has more than 27 inputs. Passage's budget in each subgroup of 81 allows the argument of [Glass](branch-ray-glass.md) to apply to (g). If a subgroup of 27 is constant (U), there must be at least 63 occurrences of (U) in its group of 81.

The large cell gives an upper bound of 54 on either exterior charge by `Foray.cell_bound`. Together they exceed 54, so both signs occur. At least one charge exceeds 27, forcing every positive count in that group of 81 to be at least ten. Thus at least one of the three colors is absent. With both signs active, `Foray.balance` propagates these counts to all groups of 81. Now (g) is binary and [Gale](branch-ray-gale.md) gives divisibility by 27 of the count between 63 and 81. It must equal 81, contradicting `Passage.fresh`. Therefore every subgroup of 27 is mixed.

When exterior values of trit six vary on fifth-trit matches, `Passage.site` supplies the extra unit of saving needed to apply `Frostline.clear` in each subgroup of 81. Thus even the groups of three are mixed in (g). The contradiction follows from `Gale.over675`.

## Verification

The four `TorusFiveArborBranchRayGuyot*.lean` proof modules passed targeted Lean checks with warnings treated as errors. [All 12 named theorems](../../checks/targeted/branch-ray-guyot-axioms.txt) report only Lean's standard axioms. The statement leaves open the case of agreement on trit six outside the constant group.
