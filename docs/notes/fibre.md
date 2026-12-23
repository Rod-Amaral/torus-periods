# Collapsing a full set of columns at a chosen slope level

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $p$ be prime. Work on a compatible graph $(x,pz(x))$ of width $p^{m+k}$. The columns $x+p^m v$, where $0≤v<p^k$, form a group with representative $0≤x<p^m$. At level $d$, call this group flat when all its outputs agree modulo $p^{m+d}$.

## Two complete groups suffice

Take an integer $q$ coprime to $p$. On the smaller width, the projected line condition is equality of $z(x)-p^d qx$ modulo $p^{m+d}$. This congruence has $p^k$ possible further residues modulo $p^{m+k+d}$. At most two points occupy each further residue by the graph's no-three-in-line condition. See [Fibre.capacity](../../proofs/Depth/TorusFiveArborFibreTwo.lean).

A flat group on the projected line contributes all $p^k$ of its points, since the variations of its input indices disappear modulo $p^{m+d}$ after multiplication by $p^d q$. Thus the projected line can meet at most two flat groups. If it meets two, it cannot contain a single point of a third group. [Fibre.pair](../../proofs/Depth/TorusFiveArborFibreStrict.lean) gives slope uniqueness for any anchor and two flat partners. This result is valid at each level where the required flatness holds. It gives no automatic control of the remaining levels or horizontal lines.

## Gaining digits from outside points

A contact at level $d$ is an outside point $y$ with input difference of order $j<m$ and output difference of order $j+d$. See [Fibre.of_orders](../../proofs/Depth/TorusFiveArborFibreExact.lean). If the group is flat at this level, the contact uses the same nonzero direction from every point of the group. That direction has strictly less than its full capacity left for internal points.

* For a group of $p$ inputs, one contact at level $d$ forces flatness at level $d+1$. The argument uses the earlier result that a changing digit on $p$ inputs must use every nonzero direction. See [Fibre.extra](../../proofs/Depth/TorusFiveArborFibreExtra.lean).
* For any odd prime, if the representative has contacts at every level from 0 to $D-1$, restrict to its group and remove $m+D$ output digits. This leaves a feasible graph on $p^k$ inputs with the height exponent reduced by $m+D$. For $k≥2$ the original exponent must therefore be at least $m+D+h_k$, where $p^{h_k}$ is the least period for width $p^k$. See [Fibre.descent and Fibre.bound](../../proofs/Depth/TorusFiveArborFibreChain.lean).

## Verification

Ten local modules passed targeted Lean checks with warnings as errors. The [axiom report](../../checks/targeted/fibre-axioms.txt) covers 22 named theorems.
