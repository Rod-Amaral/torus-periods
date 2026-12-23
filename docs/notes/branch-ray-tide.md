# Two translations at each depth

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This is a finite-field projection argument for an arbitrary prime $p$. It strengthens [the uniform projection theorem](sheaf.md) for a line using at most two input labels.

## Statement

Take a full input row $V$ of size $p^b$ in a no-three-in-line graph of width $p^{b+1}$. Fix a nonzero sign $r\in\mathbf F_p$ and a direction level $d$. Every exterior input in a set $U$ is required to meet every input in $V$ at this level and sign with unit input difference. Write $M_h(q;x,y)$ for the condition

$$
z(y)-z(x)\equiv p^dq(y-x)\pmod {p^{h+d}}.
$$

Fix $x\in V$. Suppose the points $y\in V$ with $M_2(r;x,y)$ use at most two residues modulo $p^2$. If $2\le k\le b$ and $U$ meets more than $p^{k-2}$ input classes modulo $p^k$, then

$$
p^{k-1}\mid \#\{y\in V:y\equiv x\bmod p^2,\ z(y)\equiv z(x)\bmod p^{d+2}\}.
$$

The [formal statement](../../proofs/Branch/TorusFiveArborBranchRayTideJoint.lean) also gives the consequent divisibility of individual output digit counts. At $p=3,k=4$ the threshold is ten classes out of 27. The proof uses two exterior slope records at each depth along a single path.

## Equal counts by translation

For a finite set $Y$, let $F,D:Y\to\mathbf F_p$ with $D$ taking values in $\{0,c\}$ for some $c\ne0$. Suppose both $F$ and $F-sD$ attain every field value equally often for a fixed $s\ne0$. Write $v(a),w(a)$ for the number of occurrences of $F=a$ at $D=0$ and at $D=c$, respectively. Then $v(a)+w(a)$ and $v(a)+w(a+sc)$ equal the same constant. This gives $w(a)=w(a+sc)$ for every $a$. A nonzero translation generates the additive group of the prime field. Hence both $w$ and $v$ are constant. See [Tide.rotate](../../proofs/Branch/TorusFiveArborBranchRayTideRotate.lean).

Take two slopes $q,q'$ from $x$ to exterior points, agreeing modulo $p^j$ but differing modulo $p^{j+1}$, with $j\ge1$. Their conditions $M_{j+1}$ give the same set $Y$ within $V$, since $p\mid y-x$ there. On this set put

$$
F(y)=\frac{z(y)-z(x)-p^d q(y-x)}{p^{d+j+1}}\bmod p,\qquad
D(y)=\frac{y-x}{p}\bmod p.
$$

Using $q'$ instead of $q$ replaces $F$ by $F-sD$, where $s=(q'-q)/p^j\bmod p$. The [projection onto each exterior point](../../proofs/Branch/TorusFiveArborBranchRayTideUniform.lean) makes both digits uniform, while $D$ has at most two values by assumption. Consequently the points with $D=0$ divide equally among the $p$ values of $F$. The value $F=0$ corresponds to $M_{j+2}$. This [extracts a factor of $p$](../../proofs/Branch/TorusFiveArborBranchRayTidePeel.lean) at depth $j$.

## Finding all the shifts

The exterior records modulo $p^k$ of slopes seen from $x$ have at least as many distinct values as the exterior input classes by [reciprocity](reciprocal.md). They have fixed first digit $r$. Remove this digit and use the remaining $k-1$ digits to index a tree with at most $p$ children per vertex. More than $p^{k-2}$ leaves are occupied. At least two children of the root contain leaves, and one contains more than $p^{k-3}$. Repeating in the fullest child gives [one path](../../proofs/Branch/TorusFiveArborBranchRayTideTree.lean) with an occupied sibling at every branching depth.

The record on this path supplies a common slope $q$. Each sibling supplies a $q'$ for the corresponding $j=1,\ldots,k-1$. Applying the preceding count in succession gives all $k-1$ factors, beginning with $M_2$ and $D=0$, exactly the set in the statement.

## Verification

The seven Tide modules passed targeted Lean checks. All 19 declarations in the [axiom report](../../checks/targeted/branch-ray-tide-axioms.txt) depend only on standard Lean axioms.
