# A shorter period at powers of seven

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

## Result

At every width $7^a$, $a\ge1$, the integer $7^{\lfloor 5a/2\rfloor}$ is a period. For $a\ge3$ this improves the earlier period $7^{3a-1}$ in [v1.0.2](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.0.2). At width $343$ the upper bound drops from $5{,}764{,}801$ to $823{,}543$. The [lower bound for repeated odd primes](higher-odd-powers.md) proves that $823{,}543$ is the least period there.

The improvement also applies to the factor of 7 in a mixed width $m=r7^a$, $7\nmid r$. Define $N(a)=\lfloor5a/2\rfloor-1$. Given any positive period $M$ at this width, we can replace its entire factor of 7 by $7^{N(a)+\lceil\log_7(2r)\rceil}$ and still have a period. The result gives an upper bound and does not assume minimality of the new period.

The [prime-cube argument](prime-cubes.md) generalizes the period bound to all primes at least seven. The fixed table here gives an independent proof at seven.

## Two digits at a time

The [finite table](../TorusSevenBlock.lean) encodes two horizontal base-7 digits using a value $E$ between 0 and $7^4-1$. To reconstruct the table, write $x=i+7j$ for $0\le i,j<7$ and work modulo 7 in the digit formulas.

1. Set $A(j)=0$ if $j\in\{1,2,5,6\}$ and $1$ otherwise. On those four nonzero inputs put $B(j)=1/j$. On $j=0,3,4$ put $B(j)=0,3,5$, respectively.
2. For $i=0,1,2,3$ set $a=A(j)$ and $d=-2i$. For $i=4,5,6$ set $a=-1-A(j)$ and $d=2i$. Replace $d=0$ by $1$.
3. Using least nonnegative residues for each digit, set $E(x)=[i^2]_7+49[a]_7+343[B(j)/d]_7$.

The square in the first digit separates triples with three different $i$ values. Two opposite nonzero $i$ values give the same square, so the construction assigns them disjoint sets of third digits. The reciprocal on four inputs restricts the slopes within each class. The finite check below verifies the entire table independently of how it was found.

## What Lean checks

For distinct inputs $x,y<49$, the exponent of 7 in $E(y)-E(x)$ lies between the exponent in $y-x$ and two more. For three distinct inputs $x,y,z<49$ put $u=y-x$, $v=z-x$, $s=E(y)-E(x)$ and $t=E(z)-E(x)$. Define $d=\gcd(2401,s,t)$. The table satisfies

$$
49d\mid 2401u,\qquad 49d\mid 2401v,\qquad 49d\nmid ut-vs.
$$

These checks cover 1,176 unordered pairs and 18,424 unordered triples. Lean reduces the propositions in the kernel. A permutation of a triple preserves the obstruction. Changing the horizontal lifts by multiples of 49 and the vertical lifts by multiples of 2,401 preserves the determinant modulo $49d$. Thus no choice of lifts can make the determinant zero.

## Repetition

For a width of $7^a$, let $F_0=0$ and use the square digit modulo 7 for $F_1$ (higher digits are immaterial). For $a\ge2$ set

$$
F_a(x)=E(x\bmod49)+7^5 F_{a-2}(\lfloor x/49\rfloor).
$$

A common prefix of $k$ horizontal digits gives at least $k$ shared vertical digits. For $k\ge2$ it gives at least $k+3$. Three distinct first blocks are handled by the table. If just two first blocks agree, that pair has vertical order at least three above its horizontal order, whereas the other pair has excess at most two. The two differences cannot be proportional for any choice of lifts. If all three blocks agree, divide out 49 horizontally and $7^5$ vertically and repeat. [The lift argument](../TorusSevenLift.lean) and [recursion](../TorusSevenGraph.lean) formalize this reasoning.

Now $t$ labels can be put in the lowest $D$ digits when $t\le7^D$. Use $(x,i+7^D F_a(x))$ for $0\le i<t$. No line can contain three distinct indices unless the three labels are different. The product construction then combines the labels with a cap on the complementary torus. Taking $D=\lceil\log_7(2r)\rceil$ gives the amplification bound, and [the final period argument](../TorusSeven.lean) converts it to a period for all heights.

The text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proof is under the [MIT license](../LICENSE).
