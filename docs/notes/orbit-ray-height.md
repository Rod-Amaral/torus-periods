# Parity descent works through every odd prime power

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This local work follows v1.5.0.

Consider $m,n>0$, any odd prime $p$ not dividing $mn$, and a cap of at least $m(p+1)-d$ points on the $mp$ by $np$ torus, with $d+3\le p+1$. Let
$$
B=m(m+d),\qquad C=\lfloor d/2\rfloor+(m-1)B\sum_{\substack{q\mid m\\q\ \rm prime}}q.
$$

## Statement

For **every odd prime $q$ dividing $m$**, let $r=m/q^{v_q(m)}$. Fix any two columns $a,a'$ modulo $m$ which agree modulo $r$, and a first height digit $b$ modulo $q$. Write $A_{a,b}$ for the set of projected labels in the $p$-plane among points in column $a$ with that digit. Then
$$
w=|A_{a,b}\triangle A_{a',b}|\quad\Longrightarrow\quad w(p+2-w)\le B(p+1).
$$
This [inequality](../../proofs/Orbit/TorusFiveArborOrbitRayAlong.lean) works even if $m$ is even. The prime step requires only that $q$ be odd. In particular it compares columns across the **entire** power $q^{v_q(m)}$ using only the first digit of the height.

For every **odd $m\ge3$** we obtain the following alternative.

* At least $p+1-C$ plane labels occur in every column. They yield a full colored packing on the $m$ by $n$ torus. Thus $\tau(ms,nt)=m\tau(s,t)$ for every complementary torus coprime to $mn$ with $\tau(s,t)\le p+1-C$.
* For some prime $q\mid m$, in some column a single residue of the height modulo $q$ occurs at least $(p+2)/2-B$ times.

See [the common labels](../../proofs/Orbit/TorusFiveArborOrbitRayMany.lean) and [the transfer alternative](../../proofs/Orbit/TorusFiveArborOrbitRayCrowd.lean). That file also proves that for $m=q^a,n=q^k$ in the range of the project's linear mixed-prime theorem, if
$$
q^{\lceil\log_q(p+1)\rceil-1}+C<p+1,
$$
the maximum reaches $q^a(p+1)$ or every cap within $d$ of it exhibits the concentration above. For fixed $m$ the loss $C$ grows linearly with $d$. There is no conic hypothesis. The [squarefree version](orbit-ray-global.md) can have better constants and detects concentration in multiple columns.

## Proof of descent

All tilted sections $x-cy=u$ modulo $m$ project injectively to arcs. For each fixed slope $c$, the sum of their deficits from $p+1$ is at most $d$. An arc of size $j$ has $j(p+2-j)$ tangents. Hence at most $(p+1)(m+d)$ lines are tangent to any section of this slope. Taking all slopes gives a [single exceptional set](../../proofs/Orbit/TorusFiveArborOrbitRayNoise.lean) of at most $B(p+1)$ plane lines.

Fix a plane line $L$ outside this set. Restrict attention to the indices whose plane labels lie on $L$. Every tilted section has even size on these indices. The same holds modulo every divisor of $m$ by summing disjoint sections.

For each positive divisor $u$ of $m$ let $W_u(a,b)$ count these indices with column $a$ modulo $u$ and height $b$ modulo $q$. If $uq\mid m$, add the $q$ section counts
$$
x-u c y\equiv a-u c b\pmod{uq},\qquad c=0,\ldots,q-1.
$$
An index with $x\not\equiv a\bmod u$ never enters the sum. When $x\equiv a\bmod u$ and $y\not\equiv b\bmod q$, exactly one $c$ works. When $y\equiv b\bmod q$, all $q$ values work precisely when $x\equiv a\bmod uq$. Thus the sum equals
$$
q W_{uq}(a,b)+\#\{x\equiv a\bmod u\}-W_u(a,b).
$$
The sum and the middle count are even. As $q$ is odd, $W_{uq}$ and $W_u$ have the same parity. This [identity](../../proofs/Orbit/TorusFiveArborOrbitRayCoarse.lean) can be [iterated](../../proofs/Orbit/TorusFiveArborOrbitRayDescend.lean) from $m$ down to $r$. Consequently $W_m(a,b)$ and $W_m(a',b)$ have the same parity if $a\equiv a'\bmod r$. This proves that every plane line meeting $A_{a,b}\triangle A_{a',b}$ in exactly one point is exceptional. The [singleton count](orbit-ray-parity.md) gives the result.

## From one prime power to all columns

In the absence of the stated concentration $w<p+2-2B$. The quadratic inequality then gives $w\le2B$. Summing over the $q$ digits bounds the symmetric difference between the two whole projected columns by $2qB$. Combine the estimates along the prime powers by the triangle inequality and the [Chinese remainder theorem](../../proofs/Orbit/TorusFiveArborOrbitRayControls.lean). The [total](../../proofs/Orbit/TorusFiveArborOrbitRayAcross.lean) between any two columns is at most $2B\sum q$. The same averaging argument as in the single-prime case gives the common labels.

The [targeted axiom audit](../../checks/targeted/orbit-ray-height-axioms.txt) covers 28 named results across ten incrementally checked Lean modules. Concentrated configurations and the analogous descent for the prime two remain unresolved.
