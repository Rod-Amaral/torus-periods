# Higher precision only on lines meeting three input classes

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> For the later criterion without a decomposition assumption, see [Choosing the last digit](ternary-extension.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

A [later test with one unknown per bundle](bundle-means.md) removes the higher votes even on active lines. It needs a solution of simultaneous equations and inequalities at three.

## The test at width 729

Suppose a [feasible graph](two-digit-threshold.md) exists on $729$ by $3^{14}$. Write its points as $(x,3z(x))$. For each $0\le i<243$ form the group $i,i+243,i+486$. The following check gives a sufficient condition for the smaller of the two remaining least periods.

1. Find two outputs $z$ agreeing through ten ternary digits in each group. Write $w_i$ for the repeated residue modulo $3^{10}$.
2. On these 243 indices draw the lines
   $$ w_i-3^6 S i=C\pmod{3^{10}},\qquad S,C\in\mathbb Z. $$
   A line is active when it meets at least three different input residues modulo 81. **Only at indices on active lines** require two original outputs to agree through eleven digits.
3. For $i,j$ different modulo 81 put $e=v_3(j-i)$. Require $w_i\ne w_j\bmod 3^{e+7}$.
4. Group indices into bundles by the pair $(i\bmod 81,w_i)$. Each bundle must have at most two members. At a bundle of two, look at the slopes $S$ of **all** lines through the bundle meeting another input residue modulo 81. Require at most one value of $S\bmod 3$.

Passing the test gives **$L(729)=3^{14}=4\,782\,969$** and $h_{5t+r}\le12t+h_r$ for all $t\ge0$, $r>0$, where $L(3^r)=3^{h_r}$. This is [Screen.at729](../../proofs/Lifts/TorusFiveArborScreenCount.lean). No witness at 729 is known here. The test can reject graphs that have a different decomposition.

Steps 1 and 2 suffice to make steps 3 and 4 **necessary and sufficient** for a repair preserving the ten selected digits. The repair constructs a graph $(i,3v_i)$ of width 243 at exponent 12 with $v_i=w_i\bmod 3^{10}$, no collinear triple, and $v_i\ne v_j\bmod 3^{7+v_3(j-i)}$ for every different pair. It is a [reusable block](repeat-directions.md). The eleventh digits used by the repair can be new.

## Any number of discarded digits

Take prime $p$, input width $p^{a+1+k}$, output width $p^{a+1}$, and target exponent $a+1+(d+1)$ with $d>0$. The input graph can have any height exponent. Each group consists of the $p^k$ inputs over one output column $i$. Use a strict majority through $a+d$ digits of $z$ in each group. Use lines $w_i-p^d S i=C\bmod p^{a+d}$, testing activity across residues modulo $p^a$. At active indices ask for a strict majority through $a+d+1$ digits. Pick an actual output agreeing with the longest of the required majorities.

The pair test asks for $w_i\ne w_j\bmod p^{e+d+1}$ at $e=v_p(j-i)<a$. Bundles agree in input modulo $p^a$ and in output modulo $p^{a+d}$. With the same restrictions on bundle sizes and slopes as above, the construction works for **every odd prime**. At three, the [exact equivalence](../../proofs/Lifts/TorusFiveArborScreenCount.lean) covers arbitrary choices of representatives and of final digits. The [automatic procedure](../../proofs/Lifts/TorusFiveArborScreenPoll.lean) succeeds whenever any eligible choice does. Strict majorities intersect, so all such choices have the same baseline residues, lines, bundles and required precisions.

At any prime including two, the [independent local problems](projected-repairs.md) allow larger bundles. For repairs preserving their active projections, a [test on each bundle](../../proofs/Lifts/TorusFiveArborScreenCross.lean) together with the external pair test is necessary and sufficient. The starting projection need not be feasible. The proof also accepts collective counts instead of majorities when the representatives are specified. At the smaller of two groups' requested precisions their counts must sum to more than $p^k$.

## How the count and the swap work together

The [count of lifted lines](majority-lines.md) applied at the baseline shows that every triple on a line after a change of final digits must satisfy a common equation
$$v_i-p^d S i=C\bmod p^{a+1+d}.$$
See [the slope reduction](../../proofs/Lifts/TorusFiveArborScreenBase.lean). If three different input residues modulo $p^a$ occur, all three indices are active. For the unmodified representatives the extra votes force every pair on such a line to gain at least $d+1$ digits. This contradicts the external pair test. Consequently those triples are already safe, and the argument with [active projections](../../proofs/Lifts/TorusFiveArborScreenCross.lean) applies.

At a bundle of two on an active line the same count prevents the internal direction from being the external direction. Indeed an external point on the active line can be joined to the first point at the higher precision by refining the slope, without changing its residue modulo $p$. If the internal direction were the same, this line would also hit the second point. The three points all have extra votes. The count again contradicts the pair test.

In each inactive bundle set both final digits to zero. This introduces no line with an outside point, since the internal direction is zero and every external direction is nonzero. No triple can fit inside a bundle of two. This gives a [feasible intermediate graph](../../proofs/Lifts/TorusFiveArborScreenPairs.lean) even when the initial choices had a collision on a line. Now [exchange the two final digits along the unique external direction](switch-directions.md) where necessary. At three the previous impossibility arguments for a bundle of three and for a pair with two external directions give the converse.

## All nine groups can need the exception

The following outputs, in rows indexed by $t$ and columns by $i$ for input $i+9t$, give a feasible graph on $27$ by $3^{11}$.

| $t$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 4374 | 6561 | 108 | 0 | 237 | 9 | 384 | 117 | 723 |
| 1 | 5103 | 5103 | 2295 | 2187 | 2424 | 2196 | 2571 | 2304 | 2910 |
| 2 | 0 | 729 | 837 | 729 | 966 | 738 | 1113 | 846 | 1452 |

Use $a=1,k=1,d=6$. The repeated outputs modulo $3^7$ are $0,729,108,0,237,9,384,117,723$. No group has a repeated output modulo $3^8$. There are no active lines. The bundle $0,3$ sees just one external direction, through index 1. Its lower line forces the [previous stability test](variable-repair.md) to require an unavailable extra digit.

Lean checks [the input and its 2,925 triples](../../proofs/Lifts/TorusFiveArborScreenSample.lean), [the new test](../../proofs/Lifts/TorusFiveArborScreenTrial.lean), [failure of all nine higher votes and of the earlier automatic test](../../proofs/Lifts/TorusFiveArborScreenStrict.lean). The resulting block has width 9 at exponent 9. This example separates the methods and does not improve the known period at width 9.

All [49 results](../../proofs/Lifts/TorusFiveArborScreenReview.lean) passed targeted Lean checks and reported only standard axioms.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
