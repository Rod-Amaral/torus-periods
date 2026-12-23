# When a split forces extra agreement at every depth

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $(x,3z(x))$ be a compatible graph without collinear triples on $3^m$ inputs. Suppose $m=k+t+1$ and the first $t$ ternary digits of $z$ agree everywhere. Call the next digit $f$. An input group fixes $t$ low digits and consists of three smaller groups of size $3^k$. Each smaller group has a single color $f$ by compatibility.

## The hypothesis

Fix different colors $A,B$. Suppose both occur in every input group. When $t>0$, require in addition that in each group fixing $t-1$ low digits, both colors occupy strictly more than a third of its inputs. This is [Woven](../../proofs/Depth/TorusFiveArborLensWoven.lean). A [third color is impossible](../../proofs/Depth/TorusFiveArborLensBinary.lean) because three distinct values on three distinct residues modulo 3 produce a common slope and use too much capacity. Thus the local ratios are $2:1$ or $1:2$. The second condition says the three majorities in a larger group cannot all agree.

## What follows

For either color, if two of its inputs agree through $j$ digits, their $z$ values agree through $j+t+1$ digits for every $0\le j<m$. In the notation of [the size bound](canopy.md) the color has gain $t+1$. The proof [works at all depths](../../proofs/Depth/TorusFiveArborLensLimit.lean), independently of the height. At height $3^{2m+c}$ with $0<k+c$, this implies $t\le 2c$. The [stronger counting bound](reserve.md) applies when $k>0$.

## How the proof works

Descend by the low input digits. The induction hypothesis supplies the stronger agreement within each child. Suppose it fails between two children. To test a putative split in the output, use points of the other color outside the current child. Its density gives more slope coefficients than are available after deleting one designated ternary digit. Thus [two coefficients](../../proofs/Depth/TorusFiveArborLensMany.lean) agree below that digit and differ there. The absence of collinear triples imposes capacity constraints for both coefficients.

A [digit-by-digit lift](../../proofs/Depth/TorusFiveArborLensHensel.lean) chooses an input of the original color in another child whose slope agrees to the current precision. At the next digit there are two choices of starting input and two coefficients. The resulting two nonzero changes in $\mathbb F_3$ provide all three possible residues. [One of the four choices](../../proofs/Depth/TorusFiveArborLensClash.lean) must agree for an extra digit. The entire smaller group at the starting input already takes up the corresponding capacity. The newly found input exceeds it. This excludes the proposed split.

[Later work](branch-ray-scaled.md) removes the restriction on the local majorities for the width-729 exclusion at $3\le t\le5$. The gain assertion above has its own hypotheses.

## Verification

The 14 modules passed incremental Lean checks with warnings treated as errors. The [declaration list](../../checks/targeted/TorusFiveArborLensCheck.lean.txt) and [axiom output](../../checks/targeted/lens-axioms.txt) cover 32 named theorems with only standard axioms.
