# A bound for sloping lines at one output digit

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $p$ be an odd prime. Write $L(p^m)=p^{h_m}$. Work with a feasible graph on $p^m$ inputs at height $p^n$, with points $(x,pz(x))$ and $z$ respecting congruences. For $r\in\mathbb F_p^\times$, $c\in\mathbb Z$ and level $d$, define
$$
N_d(r,c)=\#\{0\le x<p^m:z(x)\equiv c+p^drx\pmod{p^{d+1}}\}.
$$
The count concerns the indicated congruence. Many different lines on the original torus can reduce to it.

## Results

For $1\le d\le m-2$ and $n\le h_{m-d}+2d$, [SliceBound.limit](../../proofs/Depth/TorusFiveArborSliceBoundRaw.lean) gives
$$
(p+1)N_d(r,c)<2p^m .
$$
There is **no common prefix assumption**. In particular the bound holds on this entire range at $n=2m+1$ for every odd prime. If the units digit of $z$ varies, the bound also holds at $n=2m+2$ throughout $2\le d<m$. These are [low and upper](../../proofs/Depth/TorusFiveArborSliceBoundIntervals.lean).

If the first $d$ output digits are constant, record the digit at position $d$ as $f(x)$, starting the numbering at zero. For any nonzero $r$ the map $x\mapsto f(x)-rx$ must take **more than $(p+1)/2$ different values** under the first height condition. In particular it takes every value when $p=3$. See [Density.footprint](../../proofs/Depth/TorusFiveArborDensityAll.lean).

### Ternary widths

If $p=3$, $m\ge5$, $n=2m+2$ and the first output digit varies, the inequality covers all $1\le d<m$. Furthermore each count is divisible by $3^{m-d}$, so
$$
N_d(r,c)\le (3^m-3^{m-d})/2.
$$
This follows from [the active first digit](../../proofs/Depth/TorusFiveArborSliceBoundActive.lean), [divisibility](../../proofs/Depth/TorusFiveArborSliceBoundRound.lean) and [the integer bound](../../proofs/Depth/TorusFiveArborSliceBoundLevels.lean).

| Level $d$ at width 729 | Upper bound on $N_d(r,c)$ |
| --- | ---: |
| 1 | 243 |
| 2 | 324 |
| 3 | 351 |
| 4 | 360 |
| 5 | 363 |

The requirement $r\ne0$ matters. In this branch [at least 351 outputs share one residue modulo 81](linden.md). The bound on a sloping line and this lower bound on a horizontal residue are compatible. The period at 729 remains open.

## Counting projected values

A direction load $L_x(d,r)$ sums $p^j$ for partners $y$ with $j=v_p(y-x)$ and $z(y)-z(x)\equiv p^dr(y-x)\pmod{p^{j+d+1}}$. Split the inputs into $p$ rows by their units digit. Suppose a selected set has a common prefix of $d$ output digits. Record the next output digit minus $r$ times the row index. When two different rows share such a value, each point contributes to the other's load.

Consider a node of size $pH$ and a load bound $w$ on the selected points. If the number of selected points exceeds
$$
\max\{(p-1)H+w,\ (p-2)H+4w\},
$$
then the recorded value is constant in each row. Here is the count.

1. Every row has more than $w$ selected points and $2w<H$.
2. A value occurring in at least two rows has at most $2w$ points in total. Two such values would give at most $(p-2)H+4w$ points, since every other value has at most $H$.
3. If there were exactly one shared value, each row would contribute at most $w$ points to it. Every row would also need a private value, leaving too few values. Thus no value can be shared. All rows are nonempty, so each uses exactly one value.

See [the collision estimate](../../proofs/Depth/TorusFiveArborDensitySlots.lean) and [the resulting rigidity](../../proofs/Depth/TorusFiveArborDensityRigid.lean). This strengthens [the equal-size argument](linden.md) for unequally occupied rows.

## Iterating the count

At width $p^{a+1+b}$ with $a\ge1$, let membership in the selected set be determined by the first $b+1$ input digits. Suppose the selected points share $d$ output digits and all have load at most $w$ in a fixed nonzero direction at $d$. Under $n\le h_{a+1}+d+b$ the selected count cannot exceed the displayed maximum with $H=p^{a+b}$. This is [Density.limit](../../proofs/Depth/TorusFiveArborDensityBound.lean).

Indeed, exceeding the maximum gives one more common output digit within each row. Take the row with the most selected inputs and remove its first input and output digits. The new admissible load is at most $\lfloor w/p\rfloor$. The selected count still exceeds both thresholds. After $b$ steps the selection consists of whole rows and exceeds the size of $p-1$ rows. At full size the [half-capacity bound](../../proofs/Factors/TorusFivePeakGap.lean) contradicts the load hypothesis.

## From rows to a whole line

Set $U=p^{m-1}$. For a row containing $X>0$ points counted by $N_d(r,c)$ let $Y$ be the count in all other rows. At each selected point the $Y$ outside partners use direction $(d,r)$ and leave at most $(U-Y)/p$ units in row coordinates. Applying the iterated count gives
$$
pX+Y\le pU\quad\text{or}\quad pX+4Y\le(p+2)U .
$$
The arithmetic is in [Density.price](../../proofs/Depth/TorusFiveArborDensityPrice.lean). The selected set within the row is determined by $d$ input digits. This corresponds to $b=d-1$ in the iteration. For an active units digit and $d\ge2$ only $d-1$ input digits are needed, allowing $b=d-2$.

With at most two occupied rows, take the larger for $X$. Either inequality gives $(p+1)(X+Y)\le2pU$. With three or more occupied rows, the bound $Y\le U$ at each gives $X+Y\le3U/2$. This proves the [combined estimate](../../proofs/Depth/TorusFiveArborDensityEnvelope.lean), and equality in $(p+1)N=2p^m$ is impossible by coprimality.

## Verification

The [Density](../../checks/targeted/TorusFiveArborDensityCheck.lean.txt) and [SliceBound](../../checks/targeted/TorusFiveArborSliceBoundCheck.lean.txt) files received incremental Lean checks with warnings treated as errors. All 53 named theorems use only standard Lean axioms according to [the first report](../../checks/targeted/density-axioms.txt) and [the second report](../../checks/targeted/slicebound-axioms.txt). Dependencies were reused. The work is local.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
