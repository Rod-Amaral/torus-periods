# An unused direction in every output class

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $p$ be any odd prime, $m\ge1$ and $b,D\ge0$. Take a graph $(x,pz(x))$ on all $p^m$ inputs with no three points on a line at height $p^n$, with $n\le m+b+D+1$. The argument even works without the compatibility assumption on $z$.

In every nonempty class of $z$ modulo $p^D$, there is an input where the sum of the loads at levels $D,\ldots,D+b$, counting nonzero coefficients and also the zero coefficient at the last level, is **strictly** less than
$$((b+1)(p-1)+1)p^{m-1}.$$
See [late_hole](../../proofs/Depth/TorusFiveArborTransversalLate.lean). The input can depend on the class and on $D$.

## Pairing versus parity

Suppose a whole class reaches the bound. Fix a representative output $z_0$ and write $g(x)=(z(x)-z_0)/p^D$ in this class.

1. For each slope $t$ modulo $p^m$, write $t=p^j u$ by removing at most $b$ factors of $p$. At level $D+j$, the coefficient of $u$ modulo $p$ is allowed, even if $u=0$ at the last level. Saturating its load forces [exactly one partner](../../proofs/Depth/TorusFiveArborTransversalFill.lean) for each lift, in particular the lift $u$. This pairs all points of the class. Reducing the slope congruence shows that partners have equal $g(x)-tx$ modulo $p^m$. Thus every fiber of every such projection has [even size](../../proofs/Depth/TorusFiveArborTransversalHole.lean). Different pairs may be in the same fiber.
2. Fix one input $x$ of the class. Count the solutions $(t,y)$ with $y$ in the class to
$$g(y)-c\equiv t(y-x)\pmod{p^m}.$$
The count is even for every $c$. Compare $c=g(x)$ to $c=g(x)+p^{m-1}$. For $y\ne x$ the gcd of $y-x$ with $p^m$ divides $p^{m-1}$. Thus the number of slopes is unchanged, using the existing [linear congruence count](../../TorusShear.lean). The contribution at $y=x$ drops from $p^m$ to zero. This [odd difference](../../proofs/Depth/TorusFiveArborTransversalShift.lean) contradicts evenness.

The proof turns a possible equality into an obstruction without enumerating point sets. It strengthens the [uniform majority bound](sector.md) to $2t<3c$, ruling out the fourth-digit case at width 729 and height $3^{14}$. See [strict_binary](../../proofs/Depth/TorusFiveArborTransversalStrict.lean). Other digit patterns remain open.

## Verification

The 8 new modules passed targeted Lean 4.37.0 checks with warnings treated as errors. The [declaration list](../../checks/targeted/TorusFiveArborTransversalCheck.lean.txt) and [axiom output](../../checks/targeted/transversal-axioms.txt) cover 22 named theorems using only standard axioms.
