# Divisibility from the total number of exterior points

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This strengthens [Tide](branch-ray-tide.md) by removing the requirement that the exterior points be spread among different input classes at a chosen depth. The theorem works at any prime $p$.

Take a graph of width $p^{b+1}$ with a full row $V$ of size $p^b$ in one input class modulo $p$. Let $U$ be exterior points meeting every point of $V$ at level $d$ and nonzero sign $r$. Write
$$
 M_j(q;x,y)\quad\Longleftrightarrow\quad
 z(y)-z(x)\equiv p^dq(y-x)\pmod{p^{j+d}}.
$$
Assume that for each $x\in V$, the projected diagonal $M_2(r;x,y)$ uses at most two input residues modulo $p^2$ in $V$. If $|U|>p^a$, then for each $x\in V$,
$$
 p^a \mid
 \#\{y\in V:y\equiv x\pmod{p^2},\ z(y)\equiv z(x)\pmod{p^{d+2}}\}.
$$
The [formal statement](../../proofs/Branch/TorusFiveArborBranchRayWakeJoint.lean) also gives the resulting divisibility of individual output digit counts.

## Recursion through arbitrary branch depths

Choose $x\in V$ and any $q\equiv r\bmod p$ for which $M_j(q;x,w)$ holds for every $w\in U$, with $1\le j\le b$. Define
$$
 S_j(q;x)=\#\{y\in V:y\equiv x\bmod p^2,\ M_{j+1}(q;x,y)\}.
$$
Increasing $q$ by a multiple of $p^j$ preserves this count. We [prove by reverse induction on $j$](../../proofs/Branch/TorusFiveArborBranchRayWakeCount.lean) that $|U|>p^a$ implies $p^a\mid S_j(q;x)$.

If $j=b$, all points of $U$ have the same input residue modulo $p^b$. Indeed, a pair with different residues would spend positive weight on sign $r$ internally, but every exterior point already uses its full capacity on $V$. Thus $|U|\le p$, leaving only $a=0$. See [the final level](../../proofs/Branch/TorusFiveArborBranchRayWakeLast.lean).

At a smaller $j$ and for $a>0$, assign to each exterior point a [lifted slope](../../proofs/Branch/TorusFiveArborBranchRayWakeDigit.lean) $q'=q+p^jt$ satisfying $M_{j+1}(q';x,w)$. The largest of the $p$ classes has more than $p^{a-1}$ points.

* If a second class is present, [the two translations](../../proofs/Branch/TorusFiveArborBranchRayTidePeel.lean) give $S_j(q;x)=pS_{j+1}(q';x)$ for the slope of the largest class. Induction on that class supplies the remaining $a-1$ factors.
* If only one class is present, every exterior point meets the same lift $q'$. Partition the retained interior points by the next digit of the residual at slope $q'$. For an interior point $y$ in any part, the whole part has exactly $S_{j+1}(q';y)$ points. Every exterior point still meets this slope through $j+1$ digits when viewed from $y$. Thus induction gives all $a$ factors on each part. Adding the counts proves the result at $x$. This [change of center](../../proofs/Branch/TorusFiveArborBranchRayWakeCarry.lean) handles arbitrarily many levels without branching.

At $j=1$ the input congruence makes $S_1$ exactly the desired joint count. For example, 28 exterior points at $p=3$ force divisibility by 27 even if they occupy far fewer than the ten input classes required by Tide.

## Verification

The five Wake modules passed targeted Lean checks. All 14 declarations in the [axiom report](../../checks/targeted/branch-ray-wake-axioms.txt) use only standard Lean axioms.
