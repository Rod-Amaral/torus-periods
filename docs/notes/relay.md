# Pairing labels and a sharp two-color threshold

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the largest size of a set of distinct points on the $m$ by $n$ torus with no three on the image of an integer lattice line. Write $L(m)$ for the least positive period of this maximum in the height, starting at height one. In all period formulas here the positive periods are exactly the positive multiples of the displayed answer.

## 1. Two wider ranges of exact periods

### Width $6p$

Let $p\ge41$ be prime, $t=p+1$, $A=2^{\lceil\log_2 t\rceil}$ and $B=3^{\lceil\log_3 t\rceil}$. If
$$
 A+5B<7t,\qquad 3t\le2A,
 \qquad\text{then}\qquad
 \boxed{L(6p)=18ABp^2.}
$$

With just the first inequality the two candidates are $18ABp^2$ and $36ABp^2$. For all positive $n$ coprime to $p$, the first inequality gives
$$
\tau(6p,np)=6t\quad\Longleftrightarrow\quad 6AB\mid n\ \text{or}\ 9AB\mid n .
$$

See [the Lean proof](../../proofs/Growth/TorusFiveRelaySix.lean). The [earlier test](fair.md) required $A+13B<15t$. Here $B\ge t$, so every case of that test also passes this one.

### Width $2qp$

Take primes $q\ge17$, $p\ge12q+4$. Set
$$
 t=p+1,\quad K=2^{\lceil\log_2(qt)\rceil},\quad
 B=q^{\lceil\log_q t\rceil},\quad
 D=\left\lfloor\frac{2(B-t)}{q-2}\right\rfloor,\quad
 M=\max(0,2(t-D)-B).
$$

The new test and answer are
$$
 \boxed{\quad K/2<t+(q-1)M\quad\Longrightarrow\quad L(2qp)=Kq^2Bp^2.\quad}
$$

See [the full formula](../../proofs/Growth/TorusFiveInkFormula.lean). This extends the [prior test](meld.md) both in the prime range and in the allowed distance of $t$ below $B$. Indeed
$$
 t+(q-1)M\ge qt-(q-1)\left(1+\frac4{q-2}\right)(B-t),
$$
and the coefficient of $B-t$ is less than $q+4$ for these primes. The earlier coefficient was $q+8$. These are sufficient tests. The conclusions for widths $6p$ and $2qp$ need not exhaust the cases where the respective formulas hold.

| Width | Factors | $L$ |
| ---: | :--- | ---: |
| 4,038 | $6\cdot673$ | 6,085,974,362,112 |
| 12,918 | $6\cdot2153$ | 747,427,883,802,624 |
| 7,174 | $2\cdot17\cdot211$ | 15,230,723,854,336 |
| 11,134 | $2\cdot19\cdot293$ | 91,651,502,317,568 |
| 20,654 | $2\cdot23\cdot449$ | 924,323,437,625,344 |
| 41,122 | $2\cdot29\cdot709$ | 11,650,227,252,789,248 |

The [first two examples](../../proofs/Growth/TorusFiveRelaySix.lean) and [last two examples](../../proofs/Growth/TorusFiveRelayCases.lean) fail the respective older tests, also checked in Lean. The [middle examples and intervals](../../proofs/Growth/TorusFiveInkBands.lean) include the special cases $L(34p)=2^{12}17^4p^2$ for every prime $211\le p\le239$ and $L(38p)=2^{13}19^4p^2$ for every prime $293\le p\le360$.

## 2. A two-label restriction

The [earlier reduction](ridge.md) uses [Henriksson's product construction and period test](https://zenodo.org/records/24969680/files/Torus-Periods.pdf), the [prime-plane maximum of Misiak et al.](https://arxiv.org/pdf/1406.6713#page=2) and the project's [universal label theorem](universal.md). Given a binary height $U=2^a$ and $q$-component height $qB=q^{b+1}$, the equality $\tau(2qp,UqBp)=2qt$ in our ranges would give the following arrangement.

Each label $i$ has one indexed point for each binary column $x$ and field column $u$ modulo $q$. Write $S(i,x,u)$ for its binary height modulo $U$, $H(i,x,u)$ for its height in the $q$ component and $E(i,x,u)=H(i,x,u)\bmod B$. Three distinct indices that are collinear in both components must have three distinct labels. A row $(i,x)$ ranges over $u$. Call it constant when $E$ has one value throughout.

Take **any two different labels** in a fixed binary column. All their $2q$ positions project to an arc in the $q$ component, since the binary points are already collinear. The same applies if for every label and field column we select one side so that all selected binary points lie on one line. The [two-row classification](first-varying.md) applies. At the first differing digit $d<b$ of $H$, the two rows have different digits in every field column. The unordered pair of digits is independent of the field column. Below that digit all entries agree. In particular, if the two heights in one column agree through a specified digit, *every* height in the two rows agrees through that digit. See [the split](../../proofs/Growth/TorusFiveRelayPair.lean) and [the transfer](../../proofs/Growth/TorusFiveRelayFold.lean).

A useful consequence is that if one of the two rows is constant, the other has a constant digit at their first separation. More generally, suppose there is a constant row with prefix $e$ and a second row meets the branch $e\bmod q^d$ anywhere, for $d<b$. Then the second row has a constant height modulo $q^{d+1}$. A separation before $d$ is impossible. At $d$ the digit is either the common digit or the fixed alternative to the constant row's digit. See [the first separation](../../proofs/Growth/TorusFiveRelayWall.lean) and [the branch lemma](../../proofs/Growth/TorusFiveRelayDoor.lean).

## 3. Reserving binary heights

Suppose rows $(i,x)$ and $(k,y)$ are constant with the same prefix $e$, on opposite binary sides. Every binary height used by $(i,x)$ is exclusive to that label on side $x$. This holds even when the other rows belonging to $i,k$ or to a competing label are variable.

Suppose $(i,x,u)$ and $(j,x,v)$ use the same binary height with $j\ne i$. At the first separating digit $d$ of rows $(i,x),(j,x)$ they have different digits. Denote the common lower prefix by $P$. The opposite rows $(i,y),(j,y)$ must avoid $P$ altogether. If either hits it, its digit $d$ is constant by comparison with $(k,y)$. The line through the two positions at digit $d$ expresses field column as an affine function of that digit. Therefore it meets the opposite row in some column. This gives a torus line after lifting, and the original two binary points coincide. This contradiction proves the assertion and gives $k\ne i,j$. See [the line calculation](../../proofs/Growth/TorusFiveRelayDoor.lean).

Now induct on the number of common low binary digits on all three labels $i,j,k$. For the next digit, the [common-digit lemma](../../proofs/Growth/TorusFiveRidgeBit.lean) makes each label's digit $\beta_i(w)$ independent of the binary side at each field column $w$. Group positions by the bit $x-\beta_i(w)$. Each such group lies on a binary line. The [two-label restriction](../../proofs/Growth/TorusFiveRelayFold.lean) forces $\beta_i(w)=\beta_k(w)$ since the matched rows at that column cannot lie in the same group.

At column $v$, the position of $(j,x)$ lies with one of $(i,x)$ and $(k,y)$. Both positions have prefix $P$ there. Every position of $(j,y)$ lies outside $P$ and hence on a common $q$-line with this pair, by their identical field column and earlier separation from the outside position. Thus the whole row $(j,y)$ must avoid that binary group. This makes $\beta_j$ constant. The original shared binary height gives $\beta_i(u)=\beta_j(v)=\beta_j(u)$. Applying the same argument to the pair at $u$ forces $\beta_i$ constant, and then $\beta_k$ also. This gives one more common digit. At the full height it contradicts distinct binary heights at fixed $(x,u)$ for different labels. See [the exclusivity theorem](../../proofs/Growth/TorusFiveRelayReserve.lean).

## 4. Counting without discarding entire labels

The [prefix count](../../proofs/Growth/TorusFiveRidgeLoss.lean) gives at least $t-D$ constant rows on **each** binary side. Their prefixes are distinct on that side. At least $M$ prefixes therefore occur on both sides.

Give every label on each side one binary value at a fixed field column. Whenever a pair of constant rows shares a prefix across the two sides, enlarge the two allocations to their entire sets of binary values. The [allocations on each side remain disjoint](../../proofs/Growth/TorusFiveRelayPorts.lean). If each matched pair requires at least $2(r+1)$ values counting the two sides separately, the [resulting count](../../proofs/Growth/TorusFiveRelayPay.lean) and [intersection estimate](../../proofs/Growth/TorusFiveRelayRate.lean) give
$$
 U\ge t+rM .
$$
For $q=3$, the [five-point argument](../../proofs/Growth/TorusFiveFairCost.lean) permits $r=1$, giving $U+5B\ge7t$. For $q\ge17$ the result below permits $r=q-1$. Inserting these inequalities in the earlier [two successful heights argument](ridge.md) gives the formulas of Section 1.

## 5. The sharp cutoff is 17 for the two-color lemma

Let $F,G$ be two distinct graphs of functions on the prime field of order $q$, with no three points on a line in either graph. Delete their common points. Give each remaining point one of two colors. Impose this rule in both directions. If two points of the same color on one graph have a secant through a remaining point on the other, that point has their color.

For every prime $q\ge17$, **all remaining points have the same color**. At $q=13$ this fails. Take $F(u)=u^2$ and $G(u)=-u^2$. Away from $0$, color $F(u)$ red when $u^6=1$ and blue otherwise, and use the opposite color at $G(u)$. The [formal counterexample](../../proofs/Growth/TorusFiveInkThirteen.lean) checks both directions of the rule. This is a sharp threshold for this particular lemma. It does not settle the least periods for widths containing 13.

The [previous proof](meld.md) handles $q\ge23$. Its [size test](../../proofs/Growth/TorusFiveMeldBound.lean) also covers 17 and 19 when the graphs have no common point. In the remaining cases the graphs are parabolas by the [quadratic theorem](../../proofs/Growth/TorusFiveSpinChart.lean). Move a common point to the origin and use the same invertible affine change of coordinates on both graphs. They become
$$
 F(u)=u^2,\qquad G(u)=a u^2+b u,
 \qquad a\ne0,\quad b\in\{0,1\},\quad (a,b)\ne(1,0).
$$
Indeed, scale the input after translation so that the difference of the two linear coefficients divided by the first leading coefficient becomes zero or one in the new coordinates. Subtract the first affine part and scale vertically. See [the coordinate choice](../../proofs/Growth/TorusFiveInkView.lean).

A secant of $F$ at $t,x$ with $t\ne x$ meets $G$ at input $v$ exactly when
$$
 tx+av^2+bv=(t+x)v .
$$
For the reverse direction the equation is $atx+v^2=(a(t+x)+b)v$. The [transfer lemma](../../proofs/Growth/TorusFiveInkBridge.lean) verifies that these equations imply the required collinearities on the original graphs.

### How the finite proof works

For each coefficient pair there are at most 36 colored positions left. Each equation above gives two forbidden triples of color assignments, one for each choice of the repeated color. Once two assignments in a forbidden triple are fixed, the third position is forced to have the other color. Importantly this works whichever of the three positions is still unknown.

The [checker](../../proofs/Growth/TorusFiveInkCheck.lean) starts by naming the color of one point. A certificate can apply the preceding rule or split on an undecided color, proving both possibilities. Each path closes with incompatible assignments or with every remaining point known to have the first color. [Soundness for the original colors](../../proofs/Growth/TorusFiveInkLaw.lean) uses just the two secant implications. Lean checks the certificates for [31 coefficient pairs at 17](../../proofs/Growth/TorusFiveInkCases17.lean) and [35 at 19](../../proofs/Growth/TorusFiveInkCases19.lean) by kernel reduction. The search that selected the steps is outside the proof. [The combined theorem](../../proofs/Growth/TorusFiveInkSharp.lean) covers every prime from 17 onward.

For matched rows, removing the shared prefix leaves two field arcs. As in the [binary-digit argument](../../proofs/Growth/TorusFiveDuoPrefix.lean), different graphs would require a common next bit on all remaining points at every step. This makes some required secant impossible. The two field graphs must therefore coincide. Each point has a copy on the opposite side, so any two positions in one row using the same binary value would give a forbidden triple with a copy. Both rows use all $q$ different values. See [the price of the pair](../../proofs/Growth/TorusFiveInkCost.lean).

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
