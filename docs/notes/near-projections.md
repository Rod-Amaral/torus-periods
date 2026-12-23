# Nonlinear selections near a projection bound

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $m\ge1$. Suppose a finite list $(X_i,Y_i)$ has at least $mk-d$ entries and at most $k$ entries selected by $X_i\equiv tY_i+c\bmod m$ for each $t,c$. Both $k$ and $d$ are arbitrary nonnegative integers. Assume
$$
d^2<p\qquad\text{for every prime }p\mid m.
$$
For every integer function $u$ respecting congruences modulo every divisor of $m$,
$$
\boxed{k-d\le\#\{i:X_i\equiv u(Y_i)\bmod m\}\le k.}
$$
This is [Abundant.interval](../../proofs/Geometry/TorusFiveArborTiltInterval.lean). It gives [the exact count](nonlinear-projections.md) when $d=0$. The [one-point identity](near-parity.md) gives more detailed information when $d=1$.

## Application to tori

In a cap on $rm$ by $sn$ with $\gcd(rs,mn)=1$, every affine selection modulo $m$ has size at most $k=\tau(r,s)$ by the projection bound. The [Lean theorem projection_interval](../../proofs/Geometry/TorusFiveArborTiltInterval.lean) applies under the same assumptions on $d$ when the cap has at least $mk-d$ points. For example, with $m=5\cdot7$, losing at most two points from $35k$ permits every polynomial selection and forces all resulting counts into $[k-2,k]$.

A nonlinear selection need not be a line. The conclusion bounds its size. We do not infer that the selected points in the complementary factor still form a cap.

## The prime case by counting incidences

Take $m=p$ prime. Let $w(y,x)$ count points at $Y=y,X=x$ modulo $p$. Let $v_y=\max_x w(y,x)$ and let $d$ now denote the actual deficit. We claim $\sum_y v_y=k$. A smaller sum would lose at least $p$ points. Suppose the sum is $k+\ell$ with $\ell\ge1$. Write
$$
e(y,x)=v_y-w(y,x),\qquad g(t,c)=k-\sum_y w(y,ty+c).
$$
Both are nonnegative. Every row of $e$ contains a zero, its total mass over all rows is $p\ell+d$, and every row of $g$ sums to $d$. Each line of slope $t$ and intercept $c$ in $e$ sums to $\ell+g(t,c)$.

Set $R_y=\sum_x e(y,x)$. Add the sums on the $p$ lines through $(y,x)$, excluding the row itself. They count $(y,x)$ exactly $p$ times and each point of a different row once. Hence
$$
\sum_t g(t,x-ty)=p e(y,x)+d-R_y .
$$
Taking a zero in row $y$ gives $R_y\le d$. Multiply by $e(y,x)$ and sum over all points. Since $e$ is integral, $e^2\ge e$. [Counting the same pairs in the opposite order](../../proofs/Geometry/TorusFiveArborTiltEnergy.lean) gives
$$
p(p\ell+d)\le\sum_{t,c}g(t,c)(\ell+g(t,c))\le pd(\ell+d).
$$
This implies $(p-d)\ell\le d^2-d$, impossible when $p>d^2$. See [the inequality](../../proofs/Geometry/TorusFiveArborTiltExcess.lean) and [the row bounds](../../proofs/Geometry/TorusFiveArborTiltLineTotal.lean). The maximum from each row can be selected independently. Their sum gives the required upper bound.

## Higher powers and products

For $p^a$, $a\ge1$, the key [induction](../../proofs/Geometry/TorusFiveArborTiltPowerShape.lean) finds nonnegative integers $v_y$ summing to $k$ such that every affine selection from the group $Y\equiv y\bmod p$ has size at most $v_y$.

Suppose this holds for $M=p^a$. At modulus $pM$, [first reduce modulo $p$](../../proofs/Geometry/TorusFiveArborTiltProject.lean). Each line $X=tY+c\bmod p$ contains at most $Mk$ points. Inside it, use $((X-tY-c)/p,Y)$ as coordinates. Every affine selection modulo $M$ in this list comes from an original affine selection. Each line is short by at most $d$ points because the $p$ parallel lines together are short by at most $d$.

The prime case provides group bounds $w_y$ at modulus $p$ with sum $Mk$. At least one column has exactly $Mk$ points since $d<p$. Inside it the groups have sizes $w_y$. Induction there gives group bounds $v_y$ of sum $k$ and thus $w_y=Mv_y$ for every $y$.

Now apply induction inside any of the lines modulo $p$, getting bounds $v'_y$ of sum $k$. Its groups have sizes between $Mv'_y-d$ and $w_y=Mv_y$. Since $d<M$, we have $v'_y\le v_y$. Thus the same group bounds work everywhere. See [the transfer across lines](../../proofs/Geometry/TorusFiveArborTiltShape.lean).

A compatible function fixes the first input digit in each height group. Restrict to that column within the group, subtract the fixed digits on both coordinates and divide by $p$. Compatibility survives. The selected subproblem is again short by at most $d$ points. Applying [induction on the number of digits](../../proofs/Geometry/TorusFiveArborTiltPowerEvery.lean) and summing the group bounds proves the upper bound for prime powers.

For coprime factors fix an affine choice at one and use the Chinese remainder theorem at the other. The total deficit over translations of a selection is always at most $d$ once its upper bound holds for every translate. This gives the lower bound and lets us [replace one prime-power choice at a time](../../proofs/Geometry/TorusFiveArborTiltExchange.lean). No factorization of the list into independent lists is assumed.

The new modules passed targeted Lean checks. Current checks are listed in the [verification guide](../verification.md). The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
