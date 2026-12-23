# Simultaneously saving every prime in the cofactor

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Local research after v1.5.0.

Write $L(n)$ for the full least period in height of the maximum cap size at width $n$. For a large prime $p$ and a fixed cofactor $r\ge2$ write $t=p+1$, $c_q(x)=\lceil\log_q x\rceil$, $E_{q,a}=v_q(L(q^a))$ and
$$
U(r,p)=p^2\prod_{q^a\parallel r}q^{E_{q,a}+c_q((r/q^a)t)-1}.
$$
This is the existing [product upper bound](adding-a-prime.md). Put $\operatorname{rad}(r)=\prod_{q\mid r,\ q\ \mathrm{prime}}q$.

## Result

For **every pair of primes** $u<v$, arbitrarily large prime $p$ satisfy
$$
\boxed{uv\,L(uvp)\mid U(uv,p)},\qquad
v_v(L(uvp))=c_v(p+1)+1,\qquad
c_v(u(p+1))=c_v(p+1)+1.
$$
Both $u$ and $v$ are saved at the **same width**. The exponent at $v$ is exact. The result gives an upper bound at $u$.

More generally, for **every** $k\ge0$ there are arbitrarily large squarefree $r$ with $k+2$ distinct prime factors such that arbitrarily large prime $p$ satisfy
$$
\boxed{r\,L(rp)\mid U(r,p)}.
$$
The width $rp$ is squarefree with $k+3$ distinct prime factors. The exact exponent at the largest prime $v$ of $r$ is again $c_v(p+1)+1$. [Lean proves both results](../../proofs/Orbit/TorusFiveArborOrbitRayFoldMany.lean), with arbitrarily many primes $p$ above any bound. The factor $r$ is an underestimate of the possible ratio $U/L$ if further exponents drop.

For cofactors with powers, take $r=mv^j$, $j\ge1$, $2\le m<v$ and assume the arithmetic condition from [the preceding work](orbit-ray-quota.md). In particular $m=u^i$ with $u$ prime and $u^i<v$ always works. [The general conclusion](../../proofs/Orbit/TorusFiveArborOrbitRayFoldTop.lean) is
$$
\operatorname{rad}(r)L(rp)\mid U(r,p),\qquad
v_v(L(rp))=E_{v,j}+c_v(p+1)-1.
$$

## The projection step for arbitrary widths

Let $r=bq^a$ with $b\ge2$, $q$ prime, $a\ge1$, $q\nmid b$, and let $p>2r$ be prime. Suppose $0\le d<t$ and a positive height $h$, supported on primes dividing $r$, has two properties.

1. For every $s>0$ with $p\nmid s$, $\tau(rp,sp)\ge rt-d$ implies $h\mid s$.
2. The $r$ by $h$ torus supports $t+d$ labels. Each label occurs $r$ times, and every collinear triple of distinct indices must have three distinct labels.

Whenever $rt\le q^{a+k+1}+d$, the [projection theorem](../../proofs/Orbit/TorusFiveArborOrbitRayFoldUpper.lean) yields
$$
v_q(L(rp))\le E_{q,a}+k.
$$
The same $h$ and the same labeling work for every prime divisor meeting the inequality.

To see this take a complementary height $sp$ with $\gcd(s,pq)=1$ where $M=\tau(bp,sp)>q^{k+1}$. Amplify at an arbitrarily high power $q^e$ to obtain $q^aM$ points on the $rp$ by $spq^e$ torus. This reaches the threshold $rt-d$, hence $h\mid sq^e$. In the given labeling on $r$ by $h$, select the positions with horizontal coordinate zero modulo $q^a$. Each label has exactly one entry in every horizontal column by the earlier uniformity lemma. Projection now gives $t+d$ labels on $b$ by $s$. Indeed a collinear triple there would also be collinear in the removed component because the selected entries share a horizontal coordinate. Use the Chinese remainder theorem and reduce the height modulo $h$. See the [projection proof](../../proofs/Orbit/TorusFiveArborOrbitRayFold.lean).

Set $g=\max(0,bt-q^{k+1})$. Since $q^ag\le d$, use $t-g$ labels in the ordinary product order and $g$ in reverse. This needs at most $t+d$ labels on the first component and $(t-g)b+g\le q^{k+1}$ on the second. Thus the original amplification step works at the lower power. Smaller values $M\le q^{k+1}$ already fit. This is precisely [the transfer test](orbit-ray-castle.md).

## Arranging the same estimate for all primes

For the indicated cofactors $r=mv^j$, suppose there exists $d$ with
$$
129(d+8r)+257\le p,\qquad 16r^2d\le t
$$
such that for every prime $q\mid r$ some power $q^i$ satisfies
$$rt-d\le q^i<rt.$$
The [two-order allocation](orbit-ray-quota.md) at the common scale $rt$ supplies both properties of $h$. The [projection bound](../../proofs/Orbit/TorusFiveArborOrbitRayFoldAll.lean) applies once for each prime using $i=a+k+1$. The upper exponents all decrease by at least one. [The lower bound](../../proofs/Orbit/TorusFiveArborOrbitRayFoldTop.lean) at $v$ matches because $m<v$.

Finally [simultaneous approximation](../../proofs/Orbit/TorusFiveArborOrbitRayGrovePair.lean) gives arbitrarily large powers $z=2^n$ close to powers of every prime dividing $r$. Put $D=1024r^3$ and $w=\lfloor z/D\rfloor$. Use approximation within a factor $1+1/(4D)$ and choose $p$ just above $\lfloor(z+2w)/r\rfloor$. The [short prime interval estimates](../../proofs/Orbit/TorusFiveArborOrbitRayFoldBand.lean) and [existence proof](../../proofs/Orbit/TorusFiveArborOrbitRayFoldExist.lean) give the conditions with $d=8w$.

Eight modules passed targeted incremental Lean checks. The [axiom audit](../../checks/targeted/orbit-ray-fold-axioms.txt) covers 18 named theorems and reports only standard Lean axioms.
