# Pairs on binary lines

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $N=2^A$, $A\ge1$, $H=N^2/2$ and let $p$ be an odd prime. Suppose there are $2Np$ points with no collinear triple at width $Np$ and height $Hp^2$. The [single test for width 496](blocks.md) asks this existence question for $N=16$ and $p=31$.

Write $(x,y)$ for the coordinates reduced modulo $N,H$ respectively. Write $r,z$ for the original coordinates modulo $p$ and keep the full height modulo $p^2$ available. For any one of the following directions $D$, take any translate of the cyclic subgroup it generates on the binary rectangle.

* $(u,2^j)$ with $u$ odd modulo $N$ and $1\le j<A$.
* $(1,2^{A-1}u)$ with $u$ even modulo $N$.

Call these lines short. The following conclusions apply to the **original points** whose binary coordinates are on one fixed short line.

1. If at least two values of $z$ occur, there are exactly two. Each occurs once with each $r$. The line contains $2p$ points in total.
2. If at most one $z$ occurs, there are at most $p+1$ points. Each $r$ occurs either twice or zero times.

In particular, at each fixed $z$ the parity of the number of points above $(r,z)$ on that line is independent of $r$. For width 496 this excludes every line count from 33 to 61. The [quadratic graph argument](width-496.md) uses this dichotomy to rule out the full configuration.

## Why the dichotomy holds

For each $t,c\in\mathbb F_p$, take the section $r-tz=c$. It lies on one line in the $p$-by-$p^2$ component. By the Chinese remainder theorem the binary projection of this section has no collinear triple. Thus it has at most $2N$ points. For fixed $t$ the $p$ sections partition all $2Np$ points, so they all reach the bound. See [the section calculation](../../proofs/Factors/TorusFivePairedBoard.lean).

At height $H$ equality holds in the [binary direction count](../../proofs/Factors/TorusFiveBinaryTight.lean). In each section every point has exactly one other point on the short line in each listed direction. The upper bound is one because the section has no collinear triple. The lower bound on the sum over directions is $AN/2$, which equals the number of directions in the list. In particular every section cuts the fixed line in zero or two points, as proved in [the pairing lemma](../../proofs/Factors/TorusFivePairedRays.lean).

Suppose two different $z$ values occur. Two points with identical $(r,z)$ cannot occur, since the nonhorizontal line in the field plane joining that pair to a point with another $z$ would give a section with at least three points on the fixed binary line. From any point there are now exactly $p$ partners with another $z$, one for each $t$. If there are $M$ points in all, each occupied $z$ occurs $d=M-p$ times. Thus $d$ divides $M$ and hence divides $p$. The possibility $d=1$ would require $p+1$ different $z$ values. Therefore $d=p$ and $M=2p$. See [the counting proof](../../proofs/Factors/TorusFivePairedCount.lean).

If $z$ is constant, subtract it and divide the original height by $p$. This gives a configuration with no collinear triple on the $p$-by-$p$ square. Apply [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2) for the upper bound $p+1$. The pairing with $t=0$ gives the assertion about $r$. See [the reduction](../../proofs/Factors/TorusFivePairedGap.lean) and [the parity statement](../../proofs/Factors/TorusFivePairedParity.lean).

In Lean, the parameter $a$ of the board is $A-1$. The statements are conditional on a full set and do not assume any classification of such sets.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
