# Seven different columns in a nine by nine square

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

On the $9\times9$ torus, a set with no three points on one wraparound line occupies at most **seven** columns. This is sharp. Heights $0,0,1,1,4,8,4$ in columns $0,\ldots,6$ work. This count concerns distinct columns. The total maximum of nine appears in [Kurz, Table 1](https://arxiv.org/pdf/1401.4333#page=9). [Lean also checks a nine-point example](../../proofs/Geometry/TorusFiveArborNineExample.lean) with repetitions of columns. For background on the related geometry over finite rings, see [Kiermaier, Koch and Kurz on arcs over $\mathbb Z/25\mathbb Z$](https://arxiv.org/abs/1401.4340).

## At width 729

In a feasible graph on $3^6$ by $3^{14}$, at most **seven** of the nine outputs
$$
z(x),z(x+81),\ldots,z(x+648)
$$
can be equal modulo $3^{11}$, for every $0\le x<81$. This is [nine729](../../proofs/Geometry/TorusFiveArborNineFiber.lean). It gives an upper bound on concentration at the same digit used in the [majority test](majority-lines.md). That test only asks for two agreeing members per group of three, with a separation condition between groups. The new upper bound alone does not settle the period.

In general take any feasible graph $(x,3z(x))$ on $3^{a+2}$ by $3^{b+3}$. Fix $x\bmod 3^a$ and $z\bmod 3^b$. Matching points lie in a translate of a $9\times9$ subgroup, with steps $3^a$ and $3^{b+1}$. Each uses a different local column. A local line lifts to a line in the original torus by multiplying its direction coordinates by the two steps.

The [same proof](../../proofs/Geometry/TorusFiveArborNineBound.lean) works in a torus of width $9r$ and height $9s$ with $r,s>0$, without coprimality hypotheses. Among points with fixed column modulo $r$ and height modulo $s$, at most seven distinct columns occur.

## Finite proof in Lean

If eight columns occur, choose one point in each of eight of them and translate so that the omitted column is eight. Subtract an affine function from the heights so that $f(0)=f(1)=0$. This operation [preserves the condition on lines](../../proofs/Geometry/TorusFiveArborNineEight.lean). For distinct $i,j,k$ with $3\nmid j-i$, we must have
$$
(f(k)-f(i))(j-i)\not\equiv (f(j)-f(i))(k-i)\pmod9.
$$
Otherwise we can divide by $j-i$ modulo nine to obtain a line. For columns $0,3,6$, exclude $f(6)=2f(3)\bmod 9$. When $3\nmid f(3)$ also exclude $f(6)=2f(3)\bmod 3$, since then we can use height as the parameter. These are [necessary conditions](../../proofs/Geometry/TorusFiveArborNineRule.lean).

A [finite check in the Lean kernel](../../proofs/Geometry/TorusFiveArborNineTable.lean) considers $f(3),f(6),f(2),f(4),f(7),f(5)$ in that order. The conditions already exclude every assignment, even without testing every triple whose three columns agree modulo three. The [sharpness theorem](../../proofs/Geometry/TorusFiveArborNineSharp.lean) combines the bound and the construction.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
