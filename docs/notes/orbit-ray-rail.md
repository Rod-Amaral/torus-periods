# Every moving singleton uses exactly two slots

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

The weighted obstruction in [Shed](orbit-ray-shed.md) isolates the following local problem. A common prefix P contains one row i on the binary side x and q rows on the other side y. Row i on x stays in P while changing its next digit across field columns. The y rows stay in P, are constant in that digit and include the label i. Let D be its digit on y.

**Theorem.** Under these conditions for prime $q\ge17$ there is one other row j on y such that every digit of the moving row is either D or the constant digit of j. Both occur. This holds regardless of how many binary heights are spent in the prefix.

Consequently any successful use of movement in this local pattern is constrained to one target slot as in [Duet](orbit-ray-duet.md). The theorem still allows many distinct binary heights in the moved part, or a more complicated choice of the final field digit. It does not show that the full color scheme considered there is necessary.

## Proof

Write $d(u)$ for the digit used at column u by the moving row. Let $M=\{u:d(u)\ne D\}$. The earlier argument gives an anchor with digit D. Suppose that two different target digits occur on M. Take the label set T consisting of i and all the target labels, so $|T|\ge3$.

Induct on the binary digits from least significant upward, restricting the synchronization to the columns in M and both sides of the labels in T. Suppose the earlier digits already agree there. At each of these columns, the usual binary column argument implies that each label has equal current bits on its two sides. One can select for each label and column one of the two sides by fixing the difference between side and current bit. All the selected points in the restricted domain then lie on one binary line.

* For $u\in M$, let j have fixed y digit $d(u)$. The i and j bits at u agree. Otherwise one could select i on x and j on y. They share the column and q slot, so a selected i point from a moved column using another slot on x is collinear with them in the q-projection on either selected side. This contradicts the repeated label rule.
* The bit of each target label j is constant on M. Select j on y at u. The selected i point there stays in the prefix. Selecting j on x at any other column would give a repeated-label triple since that point is outside the prefix and the first two points share a column.
* Consider $u,v\in M$ with $d(u)\ne d(v)$. In the plane of columns and slot digits, join $(u,d(u))$ and $(v,d(v))$, and let $(w,D)$ be the intercept at the anchor digit. Necessarily $w\in M$. Otherwise the three x points of i are collinear. Select the binary line picking i on y at w. If the i bits at u and v differ, it picks i on x at one endpoint. At the other endpoint it picks the target row on y, by the first step. These two selected points and the intercept are collinear in the q-projection and repeat i. This contradiction proves bit equality. For two equal digits the first two steps already give the same conclusion.

These three steps synchronize the next binary digit throughout the restricted domain. At full depth this contradicts injectivity of binary heights in a column on a single side. Hence only one target digit occurs.

## Lean

The seven files with prefix `TorusFiveArborOrbitRayRail` use namespace `Torus.Duplex.Ridge.Peel`. Key results are `Bond.matching`, `Routed.intercept`, `Routed.flat`, `Single.unique_move` and `Single.two_slots`. All incremental checks and the [18-theorem axiom audit](../../checks/targeted/orbit-ray-rail-axioms.txt) passed. This is a local structure theorem and no new exact period follows here without a further argument.
