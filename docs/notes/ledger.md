# A limit on reusable constructions with a varying first digit

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $p$ be an odd prime. Use a compatible graph $(x,pz(x))$ at width $p^A$ and height $p^{2A+C}$, with $A\ge1$ and $C\ge1$. Suppose the units digit of $z$ varies. A direction $r$ at the final level $d=A+C-1$ is used if some pair with $j=v_p(y-x)$ satisfies
$$z(y)-z(x)\equiv p^d r(y-x)\pmod {p^{d+j+1}}.$$
A missing direction, including zero, permits the [repetition construction](repeat-directions.md).

We obtain two [explicit obstructions](../../proofs/Depth/TorusFiveArborLedgerLast.lean).

* For $C=1$, every final direction must occur whenever $2(A-1)>p$.
* For $p=3$, $C=2$, every final direction must occur whenever $A\ge65$.

These statements constrain the method of reusing a graph. They leave the stated height and the case of constant first digit open.

## General form

Write $h_v$ for the least exponent at width $p^v$. Suppose $2\le K\le A+1$ and $h_v\ge2v+C$ for $K\le v\le A$. Set $s=K+C-3$ and suppose $s\le A-1$. If a final direction is missing, then
$$
p+2(A-1-s)(p-1)\le p^{s+2}.
$$
This is [radius](../../proofs/Depth/TorusFiveArborLedgerRadius.lean) and [changeAxes](../../proofs/Depth/TorusFiveArborLedgerLast.lean), with $m=A-1$, $c=C-1$, $b=A+1-K$ in Lean. In the first example take $K=2$. In the second use the proved lower bound for powers of three from exponent four onwards and take $K=4$.

## Proof

Subtract $p^drx$ so the missing direction becomes zero. This preserves the first digit. Append one input digit by [joining the graph](../../proofs/Depth/TorusFiveArborLedgerJoint.lean) to a least-height graph at width $p$. The enlarged graph has width exponent $A+1$ and height exponent $2(A+1)+C$. Its first $A$ output digits on the old inputs are unchanged.

Some two different input residue classes have the same first digit. The [agreement theorem](concord.md) applied to the enlarged graph now gives a common prefix of $A+2-K$ digits throughout the two classes. Restriction back to the original graph gives $2p^{A-1}$ points with that prefix. This gains one digit over direct application to the original graph.

The final level lies $s$ digits above that common prefix. Apply the [rectangle inequality](../../proofs/Depth/TorusFiveArborLedgerScale.lean) for an absent direction with truncation $A-1-s$. This gives
$$
[p+(A-1-s)(p-1)]\,2p^{A-1}
\le p^s\,p\,(p^A+p^{A-1-s}).
$$
Cancel $p^{A-1}$ and rearrange. For $C=1$ the [multiplicity bound](../../proofs/Depth/TorusFiveArborLedgerMany.lean) also accounts for more than two input residues with the same first digit.

See the [targeted checks](../../checks/targeted/TorusFiveArborLedgerCheck.lean.txt) and [axiom log](../../checks/targeted/ledger-axioms.txt).
