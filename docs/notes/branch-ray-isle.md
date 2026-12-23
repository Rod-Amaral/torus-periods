# A local divisibility test for one projected line

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Result

At width 729, let `H : Feasible 3 6 14 z` and `T : Tint 3 6 4 z f`, so that the first four trits are common. Suppose $f=A$ throughout a group of 243, and let $g$ denote the sixth trit inside this group.

* If any final trio in the 243 is constant at trit six, then at least **711 of all 729** have fifth trit $A$. In either of the other two groups of 243 each nonmatching fifth trit occurs at most nine times. This is `Isle.exceptional`.
* With fewer than 711 matches, every final trio in the 243 splits at trit six, and all three values of trit six occur in the 243. This is `Isle.mixed`.

## A projection at one center

The [earlier divisibility theorem](branch-ray-wake.md) considered a whole input row $V$ of size $p^b$ facing a set $U$ of exterior points at one fixed direction level $d$ and nonzero sign $r$. Fix a center $x$ in $V$. Write
$$M_j(q;x,y)\quad\Longleftrightarrow\quad z(y)-z(x)\equiv p^dq(y-x)\pmod {p^{j+d}}.$$

Suppose the $y$ in $V$ satisfying $M_2(r;x,y)$ occupy at most two input residues modulo $p^2$. If $|U|>p^a$, then
$$
p^a\mid\#\{y\in V:y\equiv x\bmod p^2,\ z(y)\equiv z(x)\bmod p^{d+2}\}.
$$
The new `Isle.divisibility` requires the two-residue assumption only at $x$. In the recursive change of center, any new center $y$ still has $M_2(r;x,y)$ and $y\equiv x\bmod p^2$. Thus the projected line and input residues stay unchanged (`Isle.stay`).

## Counting large cells

For $p=3$, suppose $V$ has size $3^{b+1}$. In one of its groups of $3^b$ inputs let $n$ count a particular next trit. If $e$ exterior points in another row share one fixed contrasting trit, the corresponding projected line has total count $3^b$. Each nonempty cell on that line contains at least $e/3$ points from the load inequality. Consequently
$$3^{b+1}<3n+2e,\qquad e>3^a \quad\Longrightarrow\quad 3^a\mid n.$$
Indeed, at most one other cell can occur on that line, so the local theorem applies. This is `Isle.sparse`.

By [Horizon](branch-ray-horizon.md) and [Inlet](branch-ray-inlet.md), a constant final trio in the 243 forces some group of 81 to have at least 75 copies of one value of $g$. Here the [Frostline](branch-ray-frostline.md) exclusion gives a full 27, which is the hypothesis needed for the Inlet bound. The count is below 81 by `Passage.fresh`. If $e>9$, the displayed test forces this count to be divisible by nine, which is impossible. The two exterior signs together therefore cost at most 18. The all-three-values conclusion in the other case uses the [Gale](branch-ray-gale.md) exclusion of binary data when all trios split.

## Verification and scope

The five `TorusFiveArborBranchRayIsle` proof modules passed targeted Lean checks with warnings treated as errors. [All 14 named theorems](../../checks/targeted/branch-ray-isle-axioms.txt) report only Lean's standard axioms. The results constrain hypothetical groups of 243 with constant fifth trit. Their existence is still open.
