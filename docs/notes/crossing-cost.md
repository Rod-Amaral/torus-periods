# Counting the cost of a violation on two factors

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $m>0$. A cap on an $m$ by $n$ torus has no three points on a wraparound line. Write $d$ for an upper bound on the number of points missing from $2m$. A selection takes the entries satisfying $X=u(Y)\pmod m$. Call it compatible if $u$ preserves congruences modulo every divisor of $m$. In particular every tilted column $X=tY+c\pmod m$ is compatible.

**Theorem.** Every compatible selection takes at most two points of a cap at any positive height under these conditions.

1. For each maximal prime power $p^a$ in $m$ except $2$, require $d<D(p,a)=p^{\lfloor a/2\rfloor}+p^{\lceil a/2\rceil}-2$.
2. For every pair of distinct prime divisors $p,q$, require
$$
d<\max(2,p-1)+\max(2,q-1).
$$
Omit pairs involving 2 when $4\nmid m$.

See [secure and no_joint](../../proofs/Lifts/TorusFiveArborCrossAll.lean). This extends the [earlier result](genuine-mixed.md) to deficits that can exceed both primes. For $m=675=27\cdot25$ it allows five missing points. The very same guarantee holds at $4725=675\cdot7$. The [next step](repair-criterion.md) restores all counts simultaneously under a slightly stronger pair condition.

## Why the two losses add

Put $P=p^a$ and $Q=q^b$. First allow an arbitrary list on the product. Assume that whenever one of the two selections is affine and the other is compatible, the intersection has at most two entries. Let $d_P$ be any deficit through which the affine bound of two implies the compatible bound of two on $P$ alone. Define $d_Q$ likewise. By [the earlier count theorem](missing-positions.md) we may take $d_P=\max(1,p-2)$, with any value allowed for $P=2$.

Suppose two compatible selections take at least three entries together. We prove that the entire list is missing at least $(d_P+1)+(d_Q+1)$ entries from $2PQ$. The main difficulty is that the two local shortfalls might seem to count the same gaps twice.

### Exchanging two parallel lines

In one factor, start with the heights of three selected entries. A [linear congruence](../../proofs/Lifts/TorusFiveArborCrossGate.lean) gives an affine choice $tY+\alpha$ through the first two. Put the third on $tY+\beta$. If the intercepts agree, this is already an affine choice. Otherwise we can [exchange parts of these two lines](../../proofs/Lifts/TorusFiveArborCrossTwins.lean) to retain all three hits on one choice. Both resulting choices remain compatible.

Explicitly, use $\alpha$ at height $y$ if every divisor $b$ of $P$ with $u(y)\equiv ty+\beta\bmod b$ also has $\alpha\equiv\beta\bmod b$. Otherwise use $\beta$. The companion makes the opposite choice. At a modulus where the intercepts differ, this decision depends only on the height residue there, because all divisors of $P$ form a chain. Together the two choices partition exactly the same entries as the two original columns.

### A counting table

Perform these exchanges in both factors, keeping the three hits. Use the resulting $P$ choices as rows and the $Q$ choices as columns. All but two rows and two columns are affine. Outside their four intersections every entry of the table is at most two.

Compare the overloaded cell to its diagonally opposite cell and choose the larger. Let $R,C$ be the row and column sums through this cell. Outside that row and column, only the opposite cell could exceed two. The chosen cell was counted twice in $R+C$, and its value is at least that of the opposite cell. Hence for a list of size $N$ we have
$$
N+2P+2Q\le R+C+2PQ.
$$
This is the [corner estimate](../../proofs/Lifts/TorusFiveArborCrossCorner.lean). Within the chosen row the affine tests on $Q$ hold, yet a compatible test fails, so $R+d_Q+1\le 2Q$. Likewise $C+d_P+1\le 2P$. Adding proves the [two-factor inequality](../../proofs/Lifts/TorusFiveArborCrossBoth.lean).

### Arbitrary widths

Fixing an affine selection on one coprime factor of a genuine cap leaves a [genuine cap on the complementary width](../../proofs/Lifts/TorusFiveArborRealRestrict.lean). Parallel translates bound the remaining deficit by $d$. Induction therefore controls every selection for which one of the two distinguished components is affine. Freeze any compatible choice on the remaining factors. The [budget calculation](../../proofs/Lifts/TorusFiveArborCrossHalf.lean) again bounds the deficit by $d$, so the two-factor inequality applies. [The induction](../../proofs/Lifts/TorusFiveArborCrossAll.lean) starts with the earlier theorem when at most one small prime remains.

The [31 declarations](../../proofs/Lifts/TorusFiveArborCrossReview.lean) passed targeted Lean checks and axiom inspection. This argument gives a sufficient bound for real caps. Its sharpness at mixed widths requires a separate construction.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
