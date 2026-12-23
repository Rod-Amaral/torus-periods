# Combining partial decompositions on coprime widths

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

The [stronger mixed theorem](repair-criterion.md) now replaces the restriction to one small prime below with a bound on the sum of each pair of distinct primes. The proof here provides a base case for [the new induction](crossing-cost.md).

## Genuine caps

For a width $m>0$ and a cap of at least $2m-d$ points at any positive height, assume both conditions below.

* For each maximal prime power $p^a$ in $m$ other than $2$,
$$
d<p^{\lfloor a/2\rfloor}+p^{\lceil a/2\rceil}-2.
$$
* At most one distinct prime divisor of $m$ is at most $d$.

Then a fixed list of virtual points restores all tilted column counts, and all compatible nonlinear counts, to exactly two. In particular no compatible nonlinear choice takes three of the actual points. **A partition into two partial sheets is guaranteed for all these caps if and only if $m$ has at most two distinct prime factors.** See [general](../../proofs/Lifts/TorusFiveArborRealCases.lean) and [the prime-power theorem](genuine-threshold.md) for definitions. The deficit range here is sufficient. Its optimality over arbitrary mixed widths is open.

For example, at width $225=9\cdot25$, every cap with at least 447 points splits into two partial sheets. At width $729q$ with prime $q>52$, up to 51 points may be missing. See [mixed225 and mixed729](../../proofs/Lifts/TorusFiveArborRealCases.lean). Neither example requires a restriction on the height.

The proof [removes one prime power at a time](../../proofs/Lifts/TorusFiveArborRealGeneral.lean), always choosing a prime larger than $d$ until at most one remains. On fixing a tilted column on either factor, the entries reduce to a genuine cap on the other factor. To check this, [separate the height](../../proofs/Lifts/TorusFiveArborRealRestrict.lean) into coprime parts matching the width factors. On the fixed factor all selected entries are collinear. Any forbidden triple on the other factor would lift by the Chinese remainder theorem. The [product step](../../proofs/Lifts/TorusFiveArborRealMixed.lean) follows from the count theorem below. The [full-cap obstruction](two-axes.md) still gives counterexamples whenever three distinct primes divide $m$.

## A local test for counting completions

Let $m,n$ be coprime positive widths. The list may now have repetitions. Let $k$ be a nonnegative integer. Suppose it contains at least $mnk-d$ entries and $d$ is smaller than every prime dividing $n$. There is no corresponding size condition on the primes dividing $m$.

A counting completion at width $mn$ exists **if and only if** the following two tests pass.

* Fix any tilted column modulo $m$. Its entries have a counting completion at width $n$ with target $k$.
* Fix any tilted column modulo $n$. Its entries have a counting completion at width $m$ with target $k$.

This [equivalence](../../proofs/Lifts/TorusFiveArborRealJoin.lean) does not assume that any of the smaller completions are unique. The tests supply an upper bound of $k$ on all tilted counts at width $mn$.

To prove sufficiency, complete the lists over the ordinary columns modulo $m$, recording their missing positions modulo $n$. There are at most $d$ positions counting multiplicities. For a position $P$ that is missing on every tilted column through it, one of the slopes $0,\ldots,d$ separates it from all the other distinct missing positions. This follows from [the isolation lemma](../../proofs/Lifts/TorusFiveArborFillIsolate.lean), since a nonzero difference between these slopes is a unit.

On this isolating column use the completion modulo $m$ to select a missing entry $Q$. Combine $P,Q$ into one virtual point by the Chinese remainder theorem. For any column modulo $m$ that selects $Q$, its completion modulo $n$ must contain $P$, since it has a deficit on the isolating column. No other missing position there could account for the deficit. [Remove one copy](../../proofs/Lifts/TorusFiveArborRealHolds.lean) from each relevant completion. The isolating columns for all other positions miss the new entry. Thus all the necessary [local conditions persist](../../proofs/Lifts/TorusFiveArborRealSlot.lean). [Induction](../../proofs/Lifts/TorusFiveArborRealStitch.lean) finishes the completion.

The [31 results checked together](../../proofs/Lifts/TorusFiveArborRealJointReview.lean) passed targeted Lean checks and use only standard axioms.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
