# When the peak pattern misses a factor of two

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

At width **28,697,826**, the least height period of the actual maximum is

$$
16\,521\,727\,953\,572\,188\,676\,450\,942\,976.
$$

Recording only whether a particular upper bound is attained along the standard progression gives half this period after conversion back to height units. The [Lean example](../../proofs/Depth/TorusFiveArborPlusExample.lean) checks both periods and includes an elementary primality proof.

## A family

Let $p=3^b+2$ be prime, $p\ge2984$. Put

$$
t=p+1,\quad R=3^b=t-3,\quad A=2^{\lceil\log_2 t\rceil},\quad
B=3^{\lceil\log_3 t\rceil}=3R,\quad D=3AB.
$$

On heights $p+p^2k$, record a 1 if $\tau(6p,p+p^2k)=6t$ and a 0 otherwise. Its least positive period in $k$ is $D$. For the full sequence in height the following statements hold.

* If $A+34<2t$, every period is divisible by $2Dp^2$.
* If also $3t\le 2A$, the least period is exactly $2Dp^2$.

See [the family theorem](../../proofs/Depth/TorusFiveArborPlusEdge.lean). No infinitude of the primes satisfying these conditions is assumed. The numerical example uses $p=4\,782\,971$, $b=14$, $A=8\,388\,608$, $B=14\,348\,907$ and $D=361\,102\,068\,154\,368$.

### Why the peak repeats sooner

Here $B\ge2t$ and $A\ge t$. The existing mixing construction therefore attains $6t$ at height $Dp$. The [peak theorem in v1.5.0](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/proofs/Factors/TorusFiveDuplexPeak.lean) supplies the period $D$ in $k$ and the divisor $Dp^2$ of the full period. Its hypotheses on the relative sizes of the primes hold here. The other direction uses the prior upper bound on the exponents of 2 and 3. Under $2A\ge3t$ and $B\ge2t$ it gives a divisor of $2Dp^2$. See [the upper bound](../../proofs/Depth/TorusFiveArborPlusCeiling.lean).

### The information just below the peak

1. **A lower bound on three columns.** Start with $t$ points on an oval in the $p$-plane. Call them labels. At height $Bp$ use $R-2$ labels three times each. Give each a distinct residue $e$ modulo $R$ and place its three points at $(x,e+R c_x)$ in the ternary component, where $x=0,1,2$ and $c=(0,0,1)$. The two remaining residues give six distinct heights modulo $3R$. Give five of those heights to the five remaining labels, each at columns 0 and 1. This gives
   $$
   \tau(3p,Bp)\ge 3(R-2)+10=3t-5.
   $$
   A collinear triple would need a repeated label. Its two positions have different columns and force the third point to share their residue modulo $R$. For a triple label the last digits preclude a line. For a pair the third point would require the same height as the pair. The [general construction](../../proofs/Depth/TorusFiveArborPlusProduct.lean) works over any complementary torus coprime to 3, with $u$ triples and $v$ pairs whenever $u+v$ labels are available, $u+w\le R$ and $v\le3w$.

2. **An upper bound on six columns.** Suppose $\tau(6p,ABp)\ge6t-10$. The [common arc theorem](gap.md) applies with $m=6$, $d=10$. The larger of the two required bounds on $p$ is $37\cdot80+24=2984$. At least $t-10$ labels occur in all six columns. The [binary and ternary counting inequality](mosaic.md) on those full labels requires $4(t-10)\le A+2R$. Since $R=t-3$, this contradicts $A+34<2t$. See [both counting bounds](../../proofs/Depth/TorusFiveArborPlusBound.lean).

3. **Forcing the extra factor.** If the exponent of 2 in a period were at most $\log_2 A$, the prime-by-prime amplification theorem would give
   $$
   \tau(6p,ABp)=2\tau(3p,Bp)\ge6t-10.
   $$
   This contradicts step 2. Hence the least period contains at least one additional factor of 2, and the same holds for every period. See [the obstruction](../../proofs/Depth/TorusFiveArborPlusForce.lean).

The peak indicator used here concerns the specified progression and level $6t$. The absolute maximum over all heights at width $6p$ is $12p$. The argument addresses a loss of information in this particular projection of the data.

## Verification

The 14 Lean modules in this group include the six squarefree transfer modules described in [the geometry note](gap.md). They passed targeted checks using Lean 4.37.0. The [axiom report](../../checks/targeted/plus-axioms.txt) covers all 42 named public theorems. Together with [the geometry report](../../checks/targeted/gap-axioms.txt), these checks found only Lean's standard axioms or no axioms.
