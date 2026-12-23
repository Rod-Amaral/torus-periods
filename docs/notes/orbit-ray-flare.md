# Using all columns of a slot

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Result and assumptions

Take primes $q\ge17,\ p\ge12q+4$. Write $t=p+1,\ B=q^{\lceil\log_q t\rceil},\ g=B-t$, and let $2K$ be the smallest binary power at least $qt$. For natural numbers $h,n,s$, suppose

* $h\ge2,\ 3q\le2^s$,
* every set V on a full graph arc C in the plane over $\mathbb F_q$ whose secants avoid a graph arc of h or more points off C satisfies $|V|\le n$.

Put $D_0=2h+(s+2)n$. For any integer $R\ge0$ with $R+2D_0<q$,
$$
 (q-1)\bigl(K+(q+1)g\bigr)<(q-1)qt+Rg
 \ \Longrightarrow\
 L(2qp)=2Kp^2q^2B .
$$
This follows in Lean from the two finite assumptions. Combining it with the informal expansion argument in [Mixing](orbit-ray-mixing.md), one can take $R=q-O(q^{1-\gamma})$ for some absolute $\gamma>0$ and every sufficiently large prime q. Indeed choose $h=\lceil q^{1/2}\rceil,\ s=\lceil\log_2(3q)\rceil,\ n=\lfloor q^{1-\eta}\rfloor$ as in Mixing and absorb the logarithm by shrinking $\gamma$. The previous expansion argument alone gave $R=\lfloor q^{1-\epsilon}\rfloor$ for fixed $\epsilon>0$.

## Defects in one slot

Use the singleton notation of [Mixing](orbit-ray-mixing.md). Assume fewer than $3q$ binary heights are assigned to P on x. For each column u write $A_u,B_u$ for the x and y heights of i. As before $A_u\equiv B_u\bmod2^D$, where $D=\max(0,a-s)$, since a split before D would assign at least $2^s$ heights to P.

Fix a slot used by i on x. Let j be its occupant on y and $Y_v$ its binary heights. Let U contain the columns in that slot where the final field digit of x differs from the y copy at the same column. The x points at these columns form a graph arc off the full y arc C. Three x points on a line would already violate the board condition on the common side x.

**Cut inequality.** For any V among the q columns of C sharing a binary prefix at depth d, if $|V|>n$, then fewer than h of the x points from U lie outside that same binary prefix. Indeed the secant of any two points in V must miss every such x point. The three binary points are collinear since the two on y are in the same class and the third is outside. In the field projection the collinearity condition is exactly the vanishing determinant inside one slot. The two y points have the same label. The incidence assumption applies. At depth a every prefix has at most n y points if $|U|\ge h$, by exact equality of the two binary heights.

Suppose $|U|>D_0$. At most one child of a prefix can have more than n y points. Otherwise each would contain all but fewer than h of the x points of U, despite being disjoint. Induction back from depth a bounds each y cell of depth d by $(a-d+1)n$.

Next show $A_u\equiv Y_u\bmod2^D$ on U. For $j=i$ this was proved above. Otherwise start with congruence at depth zero and let $d<D$ be the current depth. The side-minus-bit argument in Mixing applies separately to each column of U. The x point of j at column zero, which lies outside P, must have the same binary prefix through depth $d+1$ as $Y_u$ for each u. Hence all $Y_u$ agree to that depth. If any $A_u$ differs from this common prefix, every $B_v$ must differ too. Indeed the x point of i and y point of j at u share a column and a slot, so the y point of i at v in a different slot is on a common q-line with them. If $B_v$ shares the common binary prefix, this would be a repeated-label triple on both projections. Now $A_v$ and $B_v$ agree through the current bit, so the cut inequality rules this out. This proves the claimed congruence by induction.

For every $d\le D$ there is a depth-d cell containing more than $|U|-h$ y points. Start with the entire y arc. At each step one child contains more than n y points, since $|U|-h>2n$. The cut inequality gives more than $|U|-h$ x points there, hence as many y points by the congruence just proved. At depth D the earlier bound gives $|U|-h<(s+1)n$, a contradiction. Thus each slot has at most $D_0$ defects.

## Charging and periods

By [Rail](orbit-ray-rail.md) there are only two slots. At least $q-2D_0$ columns therefore coincide in the q projection with the opposite occupant. Each such x height differs from every other x height in row i. An equal height would have to be in the same slot by the existing two-point ray argument, and then the coincident y point completes a forbidden triple. All these x heights are assigned to P. Adding q baseline heights on y gives at least $q+1+R$ assignments. If the x side alone already had $3q$, this conclusion also holds.

The weighted summation of Mixing now proves the period result. A more general intermediate theorem allows $R+8\le2q$ provided each moving singleton has total cost at least $q+1+R$, and the case with two exchanging rows opposite q rows has cost at least $3q+1+R$. In the latter case the old $4q$ bound suffices when $R<q$. These more general assumptions are recorded as `Budget q R`.

## Formal status

The 16 local modules with prefix `TorusFiveArborOrbitRayFlare` contain the Lean transfer under the finite assumptions, in namespace `Torus.Duplex.Ridge.Flare`. Key results include `Patch.cut`, `Patch.spread`, `Patch.bound`, `Gains.budget`, `necessary`, `least_clog` and `many`. The last theorem gives arbitrarily large prime clusters strictly improving the test with coefficient $R-2$ by arbitrarily large additive margins when $2\le R<q$, as in Mixing. The [targeted axiom audit](../../checks/targeted/orbit-ray-flare-axioms.txt) covers 47 theorem statements, all using only standard Lean axioms. The incidence estimate for the stated asymptotic range remains source-based.
