# Repeated digits and the growth of prime-power periods

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Use the [compatible graphs and direction weights](two-digit-threshold.md) of the previous note. Write $L(p^A)=p^{h_A}$ for the least period in height of the no-three-in-line maximum on tori of width $p^A$. In a graph $(x,pz(x))$, digits refer to $z$ and are read from the units digit upwards. Compatibility means that any shared input prefix is also shared by the outputs. Feasibility at exponent $n$ requires the graph to have no collinear triple at height $p^n$.

## Main statements

* Suppose $z$ has $d$ fixed initial digits on the whole graph. For every nonzero $r$ the weight at level $d$, direction $r$, either vanishes everywhere or reaches **at least half its capacity** at some anchor. If $A\ge2$ and $n\le h_A+d$, the second conclusion always holds.
* At width $p^{A+1}$ with $A\ge2$, consider a branch given by the first input digit. Suppose all outputs of the graph share their first $d$ digits, and the branch fixes the next digit to $v$. If $n\le h_A+d+1$, at least $(p+1)/(2p)$ of the **whole graph** must have $v$ there. For $p=3$ this is at least two thirds.
* Suppose $p$ is odd, $A\ge s+2$, and the first varying output digit has index $D\ge s-1$ and is determined by the first $s$ input digits. Then
$$
n\ \ge\ h_{A-s}+D+1+\min(s,3).
$$
This holds for every $s\ge1$. For example, with $s=3$ and $D=2$ it requires $n\ge h_{A-3}+6$. For larger $s$ we also give a criterion implying the stronger lower bound $h_{A-s}+D+1+s$.
* For odd $p$, $A\ge2$ and $k\ge2$, if $h_{A+k}=h_A+k$, every feasible graph at the minimum height for $p^{A+k}$ has its first $k$ output digits fixed. In fact, if the first two are fixed, the same conclusion holds all the way up to $n=h_A+k+2$. See the [long prefix results](../../proofs/Factors/TorusFivePeakLong.lean).

The results restrict possible optima. These arguments do not show whether an arbitrarily long sequence of minimum increments can occur.

## 1. Why half the capacity matters

For width $p^{a+1}$, the weight capacity is $H=p^a$. Divide off the first $d$ common output digits by setting $w(x)=(z(x)-z(0))/p^d$. For each of the $p$ branches $i$, record the $H$ values $w(x)-ri$ modulo $p$ for $x$ in that branch. Each occurrence of the same value in a different branch contributes one unit to direction $(d,r)$ at this anchor.

Suppose this direction has weight strictly below $H/2$ everywhere. A value occurring in two distinct branches has total count strictly below $H$. Indeed, the counts outside each of these two branches sum to less than $H$ and together count every occurrence at least once. A value confined to a single branch has count at most $H$. There are $pH$ occurrences in $p$ possible values, so every value occurs exactly $H$ times, confined to its own branch. See the [pigeonhole lemma](../../proofs/Factors/TorusFivePeakHalf.lean).

Consequently each branch has constant $w$ modulo $p$. On restricting to a branch and removing one input and output digit, $d$ common output digits remain. The weight scales down by $p$, so the same reasoning applies to each smaller graph. Induction proves there is no contribution anywhere. See [the branch step](../../proofs/Factors/TorusFivePeakThin.lean) and [the dichotomy](../../proofs/Factors/TorusFivePeakGap.lean).

For $n\le h_{a+1}+d$, when $a\ge1$, absence of the direction would allow all $d$ digits to be removed and leave a missing unit direction at minimum height. This contradicts [minimum fill](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusFiveMinimum.lean).

## 2. A majority of partners suffices

Consider width $p^{A+1}$ with $A\ge2$. Suppose a fixed branch has its first $d+1$ output digits constant. If more than half of another branch differs from it at digit $d$ in the same way, the exponent is at least $h_A+d+2$. Indeed these external partners consume more than half the capacity of a particular direction at every anchor in the fixed branch. Restricting to the fixed branch leaves $d$ common digits. If $n\le h_A+d+1$, Section 1 demands half the capacity at some anchor using internal partners alone. This is the [majority version](../../proofs/Factors/TorusFivePeakCohort.lean) of the earlier separated-branches bound.

If all branches agree through the first $d$ output digits, every point differing from the fixed branch at the next digit contributes to one of the $p-1$ nonzero directions at level $d$. For each of those directions the contribution from other branches is [constant on the fixed branch](../../proofs/Factors/TorusFivePeakCross.lean). By Section 1 it can be at most half the capacity when $n\le h_A+d+1$. Thus at most $(p-1)p^A/2$ points disagree. See the [count](../../proofs/Factors/TorusFivePeakCount.lean) and [majority theorem](../../proofs/Factors/TorusFivePeakMajority.lean).

## 3. Following a branch

Color each input by its digit $D$. Suppose the color is determined by $s$ input digits, with $D\ge s-1$. Follow a choice of these digits, ending with color $C$. At the last choice require a sibling with another constant color. At every earlier choice require that **some** input departing at that step has color different from $C$. This is the condition formalized as [Trail](../../proofs/Factors/TorusFivePeakTrail.lean).

The two last siblings separate at level $D-s+1$ after removing $s-1$ inputs and outputs. A full sibling consumes a whole direction. The final branch can therefore remove $D-s+1$ output digits by the [missing direction argument](two-digit-threshold.md), with one further removal because the resulting unit direction is absent.

Departures at the earlier choices give contributions at levels $D-s+2$ through $D$, one level per choice. At each such level one nonzero direction has positive external contribution at every anchor of the final branch. Thus internal partners never fill that direction. After the preceding removals this is a unit direction. The [spare direction theorem](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusPencilTree.lean) permits another removal. See [iteration](../../proofs/Factors/TorusFivePeakRoom.lean), [separation](../../proofs/Factors/TorusFivePeakTint.lean) and [inheritance](../../proofs/Factors/TorusFivePeakOpen.lean). Counting the $s$ removed input digits, their corresponding outputs and the extra $D+1$ outputs gives $n\ge h_{A-s}+D+1+s$.

## 4. Finding the path for up to three digits

For one digit a varying color supplies the last pair immediately. For two, take a first branch with two possible colors. At least one of the two differs from any selected outside color, so there is a path. If no such first branch exists, apply the one-digit result and $h_{j+1}\ge h_j+1$. See [two digits](../../proofs/Factors/TorusFivePeakBuds.lean).

For three digits suppose two colors $A,B$ are available at the last choice in the branch $i,j$. A color can be blocked at the first choice only if all inputs outside $i$ have that color. It can be blocked at the second choice only if all inputs inside $i$ but outside $i,j$ have that color. Blocking both colors would therefore put one fixed color on every other first branch and the other color on at least $(p-1)/p$ of branch $i$. For odd $p$ this is more than half. Section 2 already gives $n\ge h_{A'-1}+D+2$ for width $p^{A'}$, at least the required $h_{A'-3}+D+4$. Otherwise a path exists. If no final choice varies, apply the two-digit result. See the [conflict count](../../proofs/Factors/TorusFivePeakWall.lean), [selection lemma](../../proofs/Factors/TorusFivePeakReach.lean) and [three-digit bound](../../proofs/Factors/TorusFivePeakInputs.lean).

For more digits, either the first input digit alone determines the color or we can restrict to a branch where the color still varies. The restriction reduces $A,D,s,n$ by one each. Induction gives the [general estimate](../../proofs/Factors/TorusFivePeakDepth.lean).

Finally, if the first varying digit has index $D$ it is always determined by the first $D+1$ inputs, by compatibility. For $D<k$ on a graph of width $p^{A+k}$, apply the bound with $s=D+1$ and use $h_{A+k-s}\ge h_A+k-s$. We obtain $n\ge h_A+k+\min(s,3)$. This proves both assertions about long fixed prefixes.

These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs are under the [MIT license](../../LICENSE).
