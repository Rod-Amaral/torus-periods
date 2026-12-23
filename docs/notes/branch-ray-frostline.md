# Five common trits are impossible at width 729 and exponent 14

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

**[Frostline.no_five](../../proofs/Branch/TorusFiveArborBranchRayFrostlineConclusion.lean)** proves that no feasible ternary graph on 729 inputs at height exponent 14 can have all its outputs congruent modulo 243. This closes the five-common-trit branch only. The width-729 problem remains open.

Write Hk for a block on $3^k$ inputs obtained by fixing low input trits. Work with the sixth trit as the color. An H1 will be called a trio. A solid trio has three points of the same color. [Rime](branch-ray-rime.md) forces one such trio. Here we show that even one is impossible.

## A general projection inequality

Consider an H4 and its three H3 rows. Choose three row-color cells on one line of nonzero slope r over the field of three elements, and a point $x_0$ in one of the cells. Let $z$ denote the local output after restricting to the H4. For points in the three cells the residual
$$
  u(x)=\frac{z(x)-z(x_0)-27r(x-x_0)}{81} \pmod 3
$$
is integral. Keep the three residual counts within each cell. For every $a+b+c=0$, a point with residual $a$ in the first cell sees both the $b$ points in the second cell and the $c$ points in the third on one lifted slope modulo 9. Indeed the residuals as a function of row lie on an affine line over the three-element field. Its slope $s$ gives the lift $r+3s$. By slope capacity the other two counts sum to at most nine. This argument applies from any of the three cells.

[The general statement](../../proofs/Branch/TorusFiveArborBranchRayFrostlineCycle.lean) works in any ternary block on $3^{m+2}$ inputs with capacity $3^m$ and any tint depth. It uses the uncentered adjusted output in Lean, which gives the same residual differences. The [arithmetic](../../proofs/Branch/TorusFiveArborBranchRayFrostlineArrange.lean) in the application needs only the nine cyclic implications and the bound of 18 points in either exterior cell.

Fix a color A in one H3. Write $a$ for its size and suppose some nine inside it contains $k$ points of color A agreeing through three trits in the local coordinates of the nine. Their input differences in H4 are divisible by 9 and their output differences by 243, so they have one [common residual](../../proofs/Branch/TorusFiveArborBranchRayFrostlineStreak.lean).

* For $k\ge 5$ and $a\ge 11$, each exterior direction sees at most 24 points. At 21 or more, each of the two contributing cells has at most 13, falling to 12 when the total reaches 22.
* For $k\ge 6$ and $a\ge 12$, each exterior direction sees at most 18.

## A trio and its nine

All nines are mixed by [Landing](landing.md). By [Caravan](caravan.md) and [Porch](porch.md), a nine containing a solid trio supplies a color A occurring five or six times with a solid trio of its own. First exclude the six-point possibility. Then Porch applies to the five-point possibility as well.

Fix such a cell in an H3, and let $k$ be its size. Both nonzero directions are occupied from this cell in the H3. By [Jetty](jetty.md) its points agree through three trits after restriction to the nine, so the projection above applies. Write $e$ for the A count in the two other H3 rows of the H4. Since the two nonzero exterior directions together see exactly $54-e$, the projected bounds give $e\ge 6$, rising to $e\ge 18$ for six.

### Missing directions outside the H3

If one nonzero direction sees nothing, each other H3 must omit one of B and C, the two non-A colors. Their counts in the other direction are both at least nine. The elementary directional bounds at these occupied cells show they dominate the B and C counts of the original H3, respectively. If $k=6$, both counts must be nine, while another color in the H3 occurs at least ten times. For $k=5$, neither exterior count exceeds 12 by the 22-point bound above. This [leaves](../../proofs/Branch/TorusFiveArborBranchRayFrostlineSingle.lean) only $a=14$, with $e\ge 30$.

If the $k=5$ points agree through four trits in their nine, their direction cost from level four is at least 12 there. This yields $e+9\cdot 12>135$, above the H4 budget. Otherwise a point in the nine sees the solid trio in one direction at level three. This fills the entire direction on its H3 scale. The opposite direction has room for only three units because the exterior load on that side is at least 18. Hence all A's in the H3 agree through four trits. An exception would either use the filled direction or see all five A's in the other direction. Even the solid trio alone costs nine in the nine from level four. With the nine additional A's in the H3 this [forces](../../proofs/Branch/TorusFiveArborBranchRayFrostlineMissing.lean) at least $30+3(3\cdot 9+9)=138$.

### Both directions outside the H3

Now the distinguished nine agrees in A through four trits and costs at least 12 at level four and beyond. This leaves at most nine units under the H3 budget of 45 after multiplying by three. Call $w_1,w_2$ the peak directional charges at level three in H3. Each direction containing an exception to the next trit costs at least $k\ge 5$, so all exceptions are on a single line through the distinguished cell. Its projection holds at most nine points and $a\ge 11$, leaving at least two A points outside the nine matching its next trit. They cost two more, so $w_1+w_2\le 7$.

An exception in a second nine must therefore have fewer than three A's in the third nine. Otherwise it sees the distinguished cell and the third nine's A points across the two signs for a combined charge of at least eight. Any trit matching the exception in the third nine would itself be an exception using the other direction. But when the third nine has fewer than three A's, [Porch](porch.md) guarantees at least five A's in the second nine and enough exterior load to align their trits as well. Two differing aligned cells of five or more violate the same nine-point projection. This [proves agreement](../../proofs/Branch/TorusFiveArborBranchRayFrostlineSparse.lean) throughout the H3.

The H4 cost is therefore at least $e+3(3\cdot 12+a-k)$. Six is impossible, since $e\ge 18$ and $a\ge 12$. For five, $6\le e\le 9$ and $11\le a\le 12$, and the nine must cost less than 13.

## The companion color

Porch now gives a companion color B represented by four points including a solid trio in the distinguished nine, and by six points without a solid trio in another nine in the H3. Each of the two A directions outside the H3 contains at least 21 points, since together they see at least 45 and each sees at most 24. Consequently each exterior H3 contains between eight and thirteen points of either non-A color. At least $54-9-26=19$ exterior points have color B, and both exterior signs are available for B.

Both companion cells are aligned. For the six, the other nine of five A's limits one directional load to one unit and the opposite load is at most two, giving [agreement](../../proofs/Branch/TorusFiveArborBranchRayFrostlineAlly.lean) by the earlier six-point inequality. The four and the six must have the same trit since their sum exceeds nine. Thus the four cost at least 11 within their nine and get six more charges at H3. The [final contradiction](../../proofs/Branch/TorusFiveArborBranchRayFrostlineCrush.lean) is the H4 cost
$$
  3(3\cdot 11+6)+19=136>135.
$$

## Verification

The 19 new Lean modules passed targeted checks with warnings treated as errors. The [axiom report](../../checks/targeted/branch-ray-frostline-axioms.txt) covers all 50 named theorems and lists only standard Lean axioms.
