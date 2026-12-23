# Counting majorities using one fewer slope digit

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $m\ge2$ and $H=3^{m-1}$. Suppose a feasible ternary graph on $3^m$ inputs has all outputs $z$ equal modulo $H$. Its next output digit defines a color $f(x)$. Each class of inputs modulo $H$ is a trio.

Assume that each color has [gain $m$](canopy.md). This means that two inputs of that color which agree through $j$ digits have outputs agreeing through $j+m$ digits, for $0\le j<m$. Suppose also that no trio is monochrome. No color needs to be absent in any row.

* At most two colors can be the majority in a trio. If two colors both occur as majorities, the remaining color occurs in at most one third of the trios.
* [Some color occupies at least four ninths of the inputs](../../proofs/Depth/TorusFiveArborChordWhole.lean).
* At height exponent $n=2m+c$ this implies [the linear bound](../../proofs/Depth/TorusFiveArborChordCost.lean)
$$
4(m-1)\le9c+1.
$$

At $m=6,c=2$ these hypotheses are impossible. In particular, if every trio splits, **some pair of like-colored inputs fails the gain condition**. Otherwise one color would have at least 324 inputs against a [limit of 298](../../proofs/Depth/TorusFiveArborCanopyBound.lean). This leaves width 729 open. The [row theorem](flare.md) has different hypotheses and does not require gain.

## Two inequalities for three rows

Each trio has a two-to-one split. Three distinct colors would violate the direction bound at that scale. Write $M_i(A)$ for the number of trios in row $i$ with majority $A$, and $S_i(A)$ for the number containing $A$. Here the three rows are obtained by fixing one more input digit, and each consists of $N$ trios. Let $i,j,k$ be distinct rows and $A,B,C$ distinct colors. The [geometric rules](../../proofs/Depth/TorusFiveArborChordBoth.lean) are

$$
\begin{aligned}
 M_i(A)>0&\ \Longrightarrow\ M_j(B)+S_k(C)\le N,\\
 S_k(C)>0&\ \Longrightarrow\ M_i(A)+M_j(B)\le N.
\end{aligned}
$$

To see the first rule, fix a point of color $A$ in a trio where $A$ is repeated. The slopes from this point to colors $B$ and $C$ in the other two rows have the same nonzero leading digit after removal of the common power of three. Group these slopes by all but their last digit. There are $N$ possible groups. Within a color, distinct trios have [distinct groups](../../proofs/Depth/TorusFiveArborChordDigitCode.lean) by the gain assumption. In fact, a slope match to increasing precision forces the inputs to agree to the same precision, [one digit at a time](../../proofs/Depth/TorusFiveArborChordGain.lean).

A match between a repeated $B$ and any $C$ would put the two copies of $A$ and the two copies of $B$ in the same slope group as viewed from $C$. A repeated point and its partner agree to the required precision. This is [four partners](../../proofs/Depth/TorusFiveArborChordCrowd.lean) but only [three choices of the last digit](../../proofs/Depth/TorusFiveArborChordSlot.lean). Equal full slopes are forbidden. For the second rule fix $C$ from the outset. The same collision now excludes an overlap of the two majority sets.

## From the two rules to a global bound

Proceed by induction from the [bottom trios](../../proofs/Depth/TorusFiveArborQuorumBase.lean), tracking both counts in each row. Suppose $A,B$ both win in row $i$ and $C$ wins in row $j$. By induction $M_i(A)+M_i(B)=N$. Applying the first rule twice gives $S_k(A)+S_k(B)\le N$. Since each trio has two colors, $S_k(C)=N$. The first rule now forces every majority in $j$ to be $C$. The second rule forbids both $A$ and $B$ from occurring in $k$, [a contradiction](../../proofs/Depth/TorusFiveArborQuorumSeal.lean). If each row has a single majority color, those three colors cannot all be different by the second rule. Hence [at most two colors ever win](../../proofs/Depth/TorusFiveArborQuorumTrio.lean).

If both $A,B$ win somewhere and $C$ occurs in row $k$, the second rule applied in both orders forces $M_i(A)=M_j(A)$. If the three counts of majorities for $A$ differ, $C$ can therefore occur in at most one row. If they are all equal, each row has both majority colors and the induction bound applies to each. Thus $C$ occurs in [at most one third of the trios](../../proofs/Depth/TorusFiveArborQuorumFew.lean). Its count among the inputs is at most one ninth. One of the other two colors occupies at least four ninths. If a single color always wins, it occupies two thirds.

Finally, at population $4\cdot3^{m-2}$ the [integer recurrence](binary-counting.md) has value $(8m-1)3^{m-1}/9$ on the population minus one. The available capacity is $(2c+1)3^{m-1}$, proving the bound.

## Verification

The 16 modules in the two groups passed targeted Lean checks with warnings treated as errors and cached dependencies. The axiom logs cover [28 counting results](../../checks/targeted/quorum-axioms.txt) and [21 geometric and arithmetic results](../../checks/targeted/chord-axioms.txt) with only standard axioms.
