# How far a repeated digit must persist

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Write $L(p^A)=p^{h_A}$ for the least period. Work with the [compatible graph criterion](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/docs/notes/two-digit-threshold.md). A feasible graph on $p^A$ inputs at exponent $N$ has points $(x,pz(x))$ on the $p^A$ by $p^N$ torus, with no three collinear. All congruences modulo powers of $p$ pass from the inputs to $z$. We count digits of $z$ starting at the units place.

## Main statements

Let $p$ be any odd prime, $A\ge 2$, $1\le K\le A-1$, $c\ge0$. Assume a feasible graph at $N=2A+c$ and
$$h_v\ge 2v+c\quad (K\le v\le A-1).$$

If the first output digit varies, some two input residues give the same first output digit. For **every** such pair the outputs throughout the two residue classes agree modulo
$$p^{A-K+1}.$$
See [equal_prefix](../../proofs/Depth/TorusFiveArborConcordPrefix.lean). With $p=3$, $K=4$, $c=2$ the hypothesis follows from the published lower bound. At width $729$ this recovers the [previously known agreement modulo 27](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/docs/notes/ternary-six.md). It does not decide the least period at that width.

At $p=3$, suppose $A\ge4$, $K\le A-2$. If
$$4\cdot 3^{3(K-1+c)+4}\le 2A-1,$$
then **all** outputs agree modulo three and there is **one** class modulo nine outside which all outputs agree modulo nine. The exceptional class may also agree. With $K=4$ and $c=2$ this applies at $A\ge2\,324\,522\,935$. This is a restriction on attainment of the $9m^2$ lower bound at $m=3^A$. It gives no unconditional increase in the bound. See [eight_of_nine and sparse_square](../../proofs/Depth/TorusFiveArborConcordSparse.lean).

## Propagating a match

The [one-step result](../../proofs/Depth/TorusFiveArborConcordTower.lean) is local. Fix two distinct input residues $i,l$ at width $p^{m+1}$. Write $z_i(x)=\lfloor z(i+px)/p\rfloor$, using the least nonnegative representative of $i$. Suppose the two full classes agree modulo $p^d$, $d\ge1$. Suppose also that $z_i,z_l$ modulo $p^d$ are each determined by $k$ input digits, where $k\le d$ and $k<m$. If
$$N\le h_{m-k}+d+1+k,$$
then the two classes agree modulo $p^{d+1}$.

Color the two classes by the digit of $z$ at position $d$ (numbering the units digit zero). Within either child, fixing $k$ input digits cannot leave a subgraph in which every output difference gains $d+1$ additional digits over the corresponding input difference. Otherwise [removing the common digits](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/proofs/Geometry/TorusFiveArborLevelZoom.lean) would give a feasible graph at exponent $N-1-k-(d+1)<h_{m-k}$.

If the coloring of a child varies, the [earlier voting lemma](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/proofs/Geometry/TorusFiveArborLevelFirstPocket.lean) with one level remaining gives a color on which every nonzero direction at level $d$ reaches capacity somewhere. A different color anywhere in the second child would add positive load to one of these full directions. This [forces](../../proofs/Depth/TorusFiveArborConcordPressure.lean) the second child to be constant in the distinguished color. There is only one possible distinguished color. The voting lemma then gives a different majority color on which no nonzero direction at that level can be absent, since earlier digits agree. But the entire constant child fills one direction there. This is a [contradiction](../../proofs/Depth/TorusFiveArborConcordConflict.lean). Interchanging the two classes proves constancy on both. Distinct constant colors would use a whole direction externally and force the forbidden extra gain inside a child. This proves the step.

## Iterating at different depths

More generally take $D\ge1$, $N=2m+c+D+1$. Suppose both children gain $D$ digits on every pair and the classes already agree through $D$ digits. At step $d=D+j$ use $k=j$. The lower bound on $h_{m-j}$ pays for the step exactly. Starting with $j=0$ and ending with $j=m-K$ gives agreement through $D+m-K+1$ digits. After the input restriction, remove $D$ additional output digits. This leaves a feasible graph of width $p^m$ at exponent $2m+c$ with at least $m-K$ common digits. The case $D=1$ applies to every repeated value when the first digit varies. At three, the [published prefix estimate](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/docs/notes/prefix-height.md) now implies
$$3+2m<4\cdot3^{3(K-1+c)+4}.$$
See [deep_tower and deep_limit](../../proofs/Depth/TorusFiveArborConcordDeep.lean).

Apply this first with $m=A-1$ to force constancy of the first digit. If the second digit varies in two different first-digit classes, the [published two-row analysis](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/proofs/Geometry/TorusFiveArborFourCells.lean) supplies a repeated pair of cells inside one class with enough initial agreement. Both cells gain two digits on every pair. Use $D=2$, $m=A-2$ inside that class. The same bound follows, which excludes [two varying rows](../../proofs/Depth/TorusFiveArborConcordRows.lean) under the displayed size condition. The published isolated-row lemma gives the eight agreeing cells.

The [local entry point](../../checks/targeted/TorusFiveArborConcordCheck.lean.txt) lists 31 theorem checks. The [axiom lists](../../checks/targeted/concord-axioms.txt) report only Lean's standard axioms. These checks are incremental and independent of the published release build.
