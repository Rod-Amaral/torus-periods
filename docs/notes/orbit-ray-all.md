# The complete three-column color formula

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $R=3^b$ for $b\ge0$. Use $t$ colors on a list of positions on the three by $3R$ torus. Require each collinear triple of distinct indices to have three different colors. This is precisely the [Paint condition](../../proofs/Depth/TorusFiveArborRatioColor.lean) used for arbitrary products. Repetitions of a position are allowed subject to this rule.

## Exact answer

Define the integer
$$
M(R,t)=
\begin{cases}
\min\left(3t,\lfloor(11t+10R)/7\rfloor\right),&3t\le10R,\\
t+\lfloor(10R-1)/3\rfloor,&3t>10R.
\end{cases}
$$
This is the maximum length when each color must use distinct horizontal coordinates. It also gives the maximum under just the stated triple rule, apart from the following exceptions.

* If $t=1$, the maximum is $4$ for $R=1$ and $6$ for $R>1$.
* If $R=1,t=4$, the maximum is $8$.

Write $P(R,t)$ for this corrected formula. The theorem [Torus.Near.Trit.unconstrained](../../proofs/Orbit/TorusFiveArborOrbitRayMaximum.lean) proves that a list of length $N$ exists exactly when $N\le P(R,t)$. In particular, for all positive integers $r,s$ coprime to $3$ the same file proves the unconditional transfer
$$
\tau(3r,3Rs)\ge P(R,\tau(r,s)).
$$
The formula settles the small labeled component, leaving open how often a maximum in the larger product admits such a labeling. The [common arc theorem](orbit-ray-mixed.md) gives one sufficient regime.

## The high-color range with distinct columns

The [earlier packing argument](orbit-ray.md) handles $3t\le10R$. Write $H$ for the number of colors used at least twice and $F$ for the number used three times. It gives $7F+3H\le10R$ and $N\le t+H+F$. The latter gives the high-color bound unless $F=0$ and $3H=10R$. In the exceptional equality case each used color must occur twice, so $N=2H$ and $N\le t+H-1$ if $t>H$.

To prove this claim, [one extra singleton](../../proofs/Orbit/TorusFiveArborOrbitRaySpare.lean) suffices to make the bound strict. When every color has constant last height residue modulo three, split by that residue. At least one child inherits the singleton, so [induction](../../proofs/Orbit/TorusFiveArborOrbitRayStrict.lean) gives $3H<10R$. The plane case $R=1$ satisfies this automatically. Otherwise a changing pair of one color excludes a class of one tilted column $x-cy$ modulo three. If $F=0$, the other $H-1$ pairs and any singleton occupy distinct positions in the other two tilted columns. Hence $2(H-1)+1\le 6R$, which excludes equality for $R\ge3$.

For $R>1$, start with the earlier packing of $k=10R/3$ pairs. [Remove one entry](../../proofs/Orbit/TorusFiveArborOrbitRayOmit.lean) and replace it by $t-k$ copies with new colors. The remaining $2k-1$ entries and these copies yield $t+k-1$ positions. For $R=1$ put one same-color pair on each of the three nonvertical lines through the origin, excluding the origin. Put any additional colors at the unused point $(0,1)$. See [the construction](../../proofs/Orbit/TorusFiveArborOrbitRayFan.lean) and [the sharp theorem](../../proofs/Orbit/TorusFiveArborOrbitRayUniversal.lean).

## Dropping the distinct-column requirement

Assume $R\ge3$ and $t\ge2$. Suppose there are more than $M(R,t)$ entries, in particular more than $t+4$. For each of the three shears $x\mapsto x-cy$ modulo three, some pair of one color must end up in the same column. Otherwise the sheared list gives the already excluded [distinct-column packing](../../proofs/Orbit/TorusFiveArborOrbitRayShear.lean).

Each column with a repeated color contains only those two entries because the entire column lies on a line. Each other column contains at most $t$. There can be [only one exceptional column](../../proofs/Orbit/TorusFiveArborOrbitRayThin.lean) in each shear, since two would give at most $t+4$ entries in total. Thus $N\le2t+2$. Let $G$ be the set of colors causing these three exceptional columns.

* If $|G|=1$, that one color occurs at most four times. Otherwise every color occurs at most twice, by using a shear whose exceptional color is different. In either case the number of entries of colors in $G$ is at most $|G|+3$.
* All remaining colors occur at most twice. Their positions avoid the three exceptional classes $x-cy=a_c$ modulo three. This leaves [at most three of the nine residue cells](../../proofs/Orbit/TorusFiveArborOrbitRayMatch.lean), each with $R$ positions. Positions of repeated colors are distinct since any collision would give a forbidden triple with a partner. Hence at most $\lfloor 3R/2\rfloor$ remaining colors occur twice.

[Combining the counts](../../proofs/Orbit/TorusFiveArborOrbitRayTally.lean) gives
$$
N\le\min(2t+2,\ t+3+\lfloor 3R/2\rfloor)\le M(R,t),
$$
a contradiction. The [Lean proof](../../proofs/Orbit/TorusFiveArborOrbitRayPaint.lean) checks the rounding as well.

For $R=1$, any two colors together have at most four entries by the plane bound. If a color occurs at least three times, the whole list has size at most $t+2$ for $t\ge2$. Otherwise, four repeated colors would occupy eight distinct positions and no further entry can be added. In the case $t=4$ the four lines through the origin indeed give four pairs using all eight nonzero points. The [small-plane result](../../proofs/Orbit/TorusFiveArborOrbitRayRadial.lean) verifies this case separately.

The [targeted axiom audit](../../checks/targeted/orbit-ray-all-axioms.txt) covers another 47 named theorems across 17 incrementally checked Lean modules, with only standard axioms.
