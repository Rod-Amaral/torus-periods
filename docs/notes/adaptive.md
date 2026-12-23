# The exact cost of adaptive two-digit constructions

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $L(p^A)=p^{h_A}$ be the least period in height of the maximum number of points with no three on a torus line. As in [the two-digit note](two-digit-threshold.md), use a compatible graph $(x,pz(x))$ on the $p^A$ by $p^n$ torus, reading input and output digits from the units place, before multiplying $z$ by $p$. Compatible means that agreement modulo any power of $p$ passes from the inputs to the outputs. A feasible graph is compatible and has no collinear triple.

For **odd primes other than five**, take $a\ge 2$, $b\ge 0$, and $A=a+2b$. Among graphs meeting the following recursive condition for $b$ steps, the **least feasible exponent** is

$$
\boxed{h_a+5b.}
$$

In particular, if we continue until two or three digits remain, the least exponent is exactly $\lfloor 5A/2\rfloor$. This is an optimum in the class defined below. The unrestricted value $h_A$ may still be smaller. The lower bound in terms of $h_a$ holds also at five.

## The condition

At zero steps allow every graph. At a positive number of steps choose **one** first digit $i$ and set $Z_j(x)=z(i+pj+p^2x)$.

* On the remaining domain $0\le x<p^{A-2}$, $Z_j$ must be constant modulo $p^4$ for each $j$. These $p$ residues must be distinct.
* For every $j$ and every $w$ satisfying
$$
Z_j(y)-Z_j(x)=p^5(w(y)-w(x))
$$
on the remaining domain, $w$ must meet the condition for one fewer step.

The first digit chosen can depend on all earlier choices. There is no condition on the branches outside that digit beyond feasibility. The second requirement alone could hold vacuously if no scaled branch existed. The proof ensures that at least one such branch exists whenever the first requirement holds and the graph is feasible. See [the definition and lower bound](../../proofs/Factors/TorusFiveGainCascade.lean).

## Why a branch survives

For a compatible graph of width $p^B$, call level $t$ available when some fixed nonzero direction at that level has load strictly below $p^{B-1}$ at **every** input. The [removal criterion](../../proofs/Factors/TorusFiveGainRelease.lean) asks for each level from zero to $d-1$ to be available, with possibly different directions. Its consequences are as follows.

1. If all $d$ levels are available, [remove $d$ digits](../../proofs/Factors/TorusFiveGainStrip.lean) while preserving feasibility and dividing output differences by $p^d$. At each step the spare unit direction implies that all unit directions are empty, and the remaining levels shift down by one.
2. If the outputs share $d$ digits and some direction at level $d$ is absent, all $d+1$ levels are available. This follows by the [missing-direction argument](two-digit-threshold.md) and shifting levels.
3. When $d$ levels are available but the next one is unavailable, every nonzero direction at that next level reaches full load somewhere. This local conclusion replaces a minimum-height assumption.

Restrict to $i$, and then to $j$, removing one input and output digit at each restriction. We claim that for some $j$ all three initial levels of the resulting graph are available. Otherwise the proof of Section 4 of [the two-digit note](two-digit-threshold.md) applies with the three observations above. Here are the details of the change.

* In the child at $i$, the $p$ residues must already be distinct modulo $p^2$. A pair separating first at level two would give three available levels in a grandchild by observation 2. Also the first digit in the child must vary, since a quiet child could be divided by $p$ to give an injective leading digit, impossible at an odd prime. Constancy of the first digit would force quietness by observation 2 on every branch. See [the first two digits](../../proofs/Factors/TorusFiveGainActive.lean).
* A repeated leading digit exists in this child. Pick $j,k$ witnessing a repeat. These branches separate at level one, so two levels are available in both grandchildren. By observation 3 every nonzero level-two direction is full somewhere in each grandchild. This forces an outside input agreeing with either branch through two original output digits to agree with both through three, a contradiction. See [the exclusion](../../proofs/Factors/TorusFiveGainAway.lean).
* For the input beginning with $i,j$ and continuing with zeros, the [simultaneous count at the second cut](../../proofs/Factors/TorusFiveFallCuts.lean) demands an outside input of that kind or a different second digit with the same three original output digits. Both possibilities have been ruled out. See [the contradiction](../../proofs/Factors/TorusFiveGainChoose.lean).

Now two digits from restriction and three from removal give the claimed factor $p^5$. The [single-step lower bound](../../proofs/Factors/TorusFiveWeaveSteps.lean) ensures enough height for removal. Iterate on a surviving branch.

## Attainment

Starting with a minimum-height tail of width $p^a$, prepend the known two-digit table $b$ times. Its output differences on each branch are exactly $p^5$ times the tail differences. Hence every allowed choice of $w$ differs from the tail only by an additive constant on the domain. The [translation lemma](../../proofs/Factors/TorusFiveGainMove.lean) shows that the condition persists. Use $h_2=5$ and $h_3=7$ to get the final floor formula. See the [two exact equivalences](../../proofs/Factors/TorusFiveGainThreshold.lean).

These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs are under the [MIT license](../../LICENSE).
