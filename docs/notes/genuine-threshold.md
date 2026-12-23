# Sharp decomposition threshold for actual caps at prime powers

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $m=p^a>2$, with $p$ prime and $a\ge 1$. At any positive height, take a cap of $N$ points on the width-$m$ torus. Thus no three points lie together on one wraparound line. Put
$$
D(p,a)=p^{\lfloor a/2\rfloor}+p^{\lceil a/2\rceil}-2.
$$

**The first possible failure of each of the following conclusions occurs exactly at deficit $D(p,a)$ from $2m$.**

1. The cap splits into two partial sheets. In each sheet the columns are distinct, and agreement on the first $j$ column digits forces agreement on at least $j+1$ height digits for $0\le j<a$.
2. Every choice $X=u(Y)\bmod m$ takes at most two points whenever $u$ preserves congruences at all divisors of $m$.
3. One list of $2m-N$ additional integer points restores the count to exactly two in every such choice. These additional points are virtual. They need not preserve the cap property.

This is [power_laws](../../proofs/Lifts/TorusFiveArborRealLaw.lean). [The exact-deficit theorem](../../proofs/Lifts/TorusFiveArborReal729.lean) for the partition applies whenever at least three points remain. Width two always admits these conclusions.

| Width | Full size | Largest guaranteed deficit | Sharp failure size |
|---:|---:|---:|---:|
| 9 | 18 | 3 | 14 |
| 16 | 32 | 5 | 26 |
| 25 | 50 | 7 | 42 |
| 81 | 162 | 15 | 146 |
| 243 | 486 | 33 | 452 |
| 729 | 1,458 | 51 | 1,406 |

The [corresponding bound for lists](missing-positions.md) at width 729 guaranteed just one missing point. The improvement uses the full cap condition.

**The maximum must be even whenever it is strictly above the failure size.** At width 729 this excludes all 26 odd values from 1,407 to 1,457. The [Lean proof](../../proofs/Lifts/TorusFiveArborRealEven.lean) reuses the [cloning argument](near-parity.md). After reduction to a prime-power height, two copies of the larger sheet, with a shift, form a cap. At a maximum the two sizes must therefore be equal. For $a=1$ the earlier parity theorem suffices.

## Why the guarantee holds

Suppose $a\ge 2$. At least three entries remain in the stated range. Their heights cannot all agree, since a horizontal line would contain three. Subtract a common height and divide out the largest power of $p$ common to the differences. The [new heights](../../proofs/Lifts/TorusFiveArborRealDigits.lean) have at least two residues modulo $p$. A forbidden line in the new coordinates would give one in the original coordinates by multiplying its vertical step back. In particular every tilted column $X=tY+c\bmod m$ takes at most two entries in the new coordinates.

Now take the local coordinates from the [pooled-line theorem](pooled-lines.md) to be the new height and the original column. The earlier theorem bounds how many points can remain if a pair in one height class shares a tilted column. Its key estimate comes from a branch of depth $j$ where the next height digit varies. A shortfall of at least $p^j+p^{a-j}-2$ is required. Minimizing over $j$ gives $D(p,a)$. The [application of the estimate](../../proofs/Lifts/TorusFiveArborRealEdge.lean) uses the actual given columns throughout. Consequently there are exactly two first height digits and each group separately meets each tilted column at most once. Restoring the common height digits preserves the extra digit of agreement inside each sheet.

The [same proof](../../proofs/Lifts/TorusFiveArborRealStrong.lean) works inside any slice $X=tY+c\bmod r$ at width $rp^a$ with $r$ coprime to $p$. On dividing about a common height $z$ by a factor $l$, the slice becomes $X=tlY'+tz+c\bmod r$. Combining this with a tilted column at the prime power gives one at the full width by the Chinese remainder theorem.

Within a partial sheet, assign a missing column the height of an existing point agreeing on as many column digits as possible. This [keeps the sheet condition](../../proofs/Lifts/TorusFiveArborRealAdd.lean). Filling both sheets in this way [completes the counts](../../proofs/Lifts/TorusFiveArborRealSupply.lean).

## Sharpness

Write $h=\lfloor a/2\rfloor$, $r=a-h$, with $a\ge2$. Use these pairs $(U,v)$ with $0\le v<p^a$.

| $U$ | Allowed $v$ |
|---:|---|
| $0$ | $0$ and all $v$ not divisible by $p^h$ |
| $p^h$ | $0$ |
| $1$ | all $v$ not divisible by $p^r$ |

Let $z$ be a feasible graph at width $p^a$ and height $p^{h_a}$, where $h_a$ is the exponent of $p$ in its period. The points
$$
(X,Y)=(v,U+p^{a+1} z(v))
$$
form a genuine cap at height $p^{a+h_a}$ by the [layout lemma](../../proofs/Lifts/TorusFiveArborPoolLayout.lean). The [choice](../../proofs/Lifts/TorusFiveArborRealTriangle.lean) taking column zero when $p\mid Y$ and column one otherwise takes the three entries $(U,v)=(0,0),(p^h,0),(1,1)$. No partition or counting completion can exist. See [sharp](../../proofs/Lifts/TorusFiveArborRealSharp.lean). For an odd prime width, the [separate example](../../proofs/Lifts/TorusFiveArborRealOdd.lean) uses $p+1$ points on the square, with an explicit four-point construction for $p=3$.

At width 729 the counterexample works at height $3^{21}$ by [sharp729](../../proofs/Lifts/TorusFiveArborReal729.lean). The threshold ranges over all heights. It does not settle whether a full cap exists at height $3^{14}$.

The [34 results checked together](../../proofs/Lifts/TorusFiveArborRealReview.lean) used only standard Lean axioms. The new modules passed targeted checks.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
