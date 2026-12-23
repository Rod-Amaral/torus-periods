# Counting blocked binary heights at width $6p$

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Local research after v1.5.0.

## Result

Let $p\ge41$ be prime, $t=p+1$, $A=2^{\lceil\log_2t\rceil}$, $B=3^{\lceil\log_3t\rceil}$, and $D=3AB$. The [earlier criterion](balanced-six.md) excluded the smallest candidate height when $2A+5B<9t$. The new sufficient test is

$$A+2B<4t.$$

Since $B\ge t$, this includes all cases of the earlier test. Under the new test the following conclusions hold.

* For every $n\ge1$ coprime to $p$, $\tau(6p,np)=6t$ exactly when $2D\mid n$ or $3D\mid n$.
* The indicator of attaining $6t$ at heights $p+p^2k$ has least period $6D$ in $k$.
* The full least period $L(6p)$ is either $6Dp^2$ or $12Dp^2$. If $3t\le2A$, then $L(6p)=6Dp^2$ and this number divides every period.

These statements use the [six-column height and period reduction](six-prime.md) from the project. The new input is the obstruction at the smallest candidate. The gap between this obstruction and the construction at $A+B\ge3t$ remains open.

| Width | $p$ | $A$ | $B$ | Conclusion for $L$ |
| ---: | ---: | ---: | ---: | --- |
| 2,994 | 499 | 512 | 729 | 1,672,904,254,464 or twice this |
| 3,786 | 631 | 1,024 | 729 | 5,350,060,689,408 |
| 31,998 | 5,333 | 8,192 | 6,561 | 27,515,388,797,927,424 |

[Lean checks](../../proofs/Depth/TorusFiveArborMosaicPeriod.lean) include failure of the previous test in all three examples.

## The new counting argument

The [board](relay.md) has $t\ge2$ labels. Each label occurs once in each pair of columns $(x,u)$, with $x$ binary and $u$ ternary. It has a binary height modulo $U=2^a$ and a ternary height modulo $3V$, where $V$ is a power of three. A collinear triple of distinct positions in both components has to use three different labels. We prove

$$4t\le U+2V.$$

The case $V=1$ is impossible. Otherwise group the rows on a side by their ternary prefix modulo $V/3$ at $u=0$. A group with at least two rows on a side keeps this prefix at every column on that side. At most three rows fit per side. With three, each row has a constant next trit. The [two-row rule](coupled.md) shows that a varying row among two forces both to vary by exchanging two trits.

On each side, assign a group every binary height at column zero of one of its rows. Also assign it a whole interval of residues agreeing modulo $2^d$ whenever the interval contains a position and **every** position on that side in the interval belongs to the group by its actual ternary prefix there. This includes unused binary heights. Intersecting intervals are nested, so their occupied positions force the same group. The column-zero assignments also agree on overlaps, by injectivity at that column. Thus no binary value is charged twice on a side. See the [disjointness proof](../../proofs/Depth/TorusFiveArborMosaicPlots.lean).

If $s$ rows lie in a group across the two sides, let $C$ be the sum of the two assigned counts. We show $4s\le12+C$. For $s\le4$ use $C\ge s$. For $s=6$, or for $s=5$ with all those rows constant in the next trit, use the existing matched-row count, giving 12 or 8. When two rows vary opposite three constant rows, both varying labels occur among the three. If both varying trits occur among those two labels on the full side, the earlier two matches cost at least eight.

In the remaining case let $x$ be the full side and $y$ the other side. Label $i$ is present only on $x$ in this group. Label $j$ occurs on both sides and its constant trit on $x$ never occurs in its varying row on $y$. Label $k$ is the third row on $x$ and also belongs on $y$.

1. Find the first bit $d$ where the positions of $i,j$ cease to agree. If each label at every $u$ still agreed across the two sides in that bit, selecting the side by that bit or its complement would give two sets of positions on binary lines. In the selection containing $(i,x,0)$, the two-row rule fixes $i$ on $x$ throughout. This forces the selected trit of $j$ to be constant. The varying row on $y$ and its disjoint trits force $j$ to stay on $x$ too. This contradicts the choice of $d$. See the [selection argument](../../proofs/Depth/TorusFiveArborMosaicLink.lean).
2. At a column $u$ where one label differs across the sides, the two labels exchange halves of their common interval. A third label at that column must lie outside the interval on both sides. Otherwise its binary point lies on a line with both occurrences of one of the first two labels, and the ternary points are vertical. See the [exchange argument](../../proofs/Depth/TorusFiveArborMosaicSwap.lean).
3. The entire interval on $x$ is reserved for the group. In the half containing $j$ on $x$, a position from outside would make a forbidden triple with the two copies of $j$ at $u$. In the other half, which contains $j$ on $y$, this exclusion holds on $y$. If an outsider on $x$ entered that half, none of its positions on $y$ could enter there because every row in the group on $y$ is also in it on $x$. At the first separating ternary digit, if its opposite row shared the preceding prefix, that row would have constant digit there. The ternary line through the outsider and $(i,x,u)$ would meet the opposite row, yielding a forbidden triple. Otherwise the bit argument of the earlier proof forces $i,j$ and the outsider to agree through bit $d$, also impossible. See the [exclusion](../../proofs/Depth/TorusFiveArborMosaicFence.lean) and [interval theorem](../../proofs/Depth/TorusFiveArborMosaicInterval.lean).
4. The interval has size at least four. The varying row of $j$ on $y$ uses two different binary values because equal binary values at distinct trits would give a line meeting its constant opposite row. Neither value can be used by $i$ on $y$ because $j$ stays inside the group on both sides and $i$ is outside on $y$. The interval thus has at least three values and its size is a power of two. See the [depth proof](../../proofs/Depth/TorusFiveArborMosaicDepth.lean).
5. On $x$ count four values in the interval plus $k$ outside at $u$. On $y$ count the two values of $j$ and one of $k$ outside. All positions of $j,k$ on their respective sides have heights exclusive to this group since their opposite copies also lie in it. Thus the group costs at least $5+3=8$. See the [count](../../proofs/Depth/TorusFiveArborMosaicEight.lean) and [five-row case](../../proofs/Depth/TorusFiveArborMosaicFive.lean).

Summing $4s\le12+C$ over $V/3$ groups gives $8t\le4V+2U$, as required. See the [summation](../../proofs/Depth/TorusFiveArborMosaicRate.lean) and the [axiom report](../../checks/targeted/mosaic-axioms.txt). The Lean modules were checked incrementally against existing dependencies. The release-wide build predates this work.

## Separate experimental check

For $t=6,\ U=8,\ V=9$ the new inequality still allows a board. The [finite search](../../experiments/mosaic_all.py) using [the board encoding](../../experiments/arcsix.py) found no solution in any of 106 distributions up to the stated symmetries. It assigns a first ternary digit per row, uses the two-row restriction, and fixes the names of the digits in order of occurrence. The distributions count labels by the first digit on each side, modulo simultaneous permutation of digit names and exchange of sides. This search is exploratory and has no Lean completeness certificate. Its outcome is independent of the proof above.
