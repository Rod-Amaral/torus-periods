# Can we count unused directions across every level?

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

> **Scope.** Earlier proposal. The unweighted claim below remains open. See [the proved weighted bound](falcon.md).

## The proposed bound

At width $p^{m+1}$ assume the graph has a common prefix of length $m$. A group consists of the $p$ final inputs over the same $m$ input digits. Color each input by the next output digit. Call a group good if two outputs agree through $2m+1$ digits. For $p\ge7$, the aim is to prove that at least $p^m/p^{p-2}$ groups are good or monochromatic. At height exponent $2(m+1)+1$ an existing lemma makes every monochromatic group good.

A group lacking such a close pair must pay for its repeated colors. Fix an input of each color in it. Each other input of that color splits from the chosen one at some digit $m+d$, with $1\le d\le m$. The slope and initial color give a line meeting only one occupied cell across the children at depth $m-d$. The same slope at the same depth and color cannot be used twice, by saturation. Hence the number of these lines encountered along the path is at least $p-s$ if the group uses $s$ colors.

## How to choose a path

At an internal node let $S_i$ be the colors under child $i$, let $u$ be the size of their union, $s_i=|S_i|$, $t=\sum_i s_i/p$. Child $i$ is charged $r_i$ for the nonhorizontal, nonvertical lines with just one occupied cell, at this child. A child of size one gives an entire subtree of monochromatic groups. Otherwise all sizes are at least two.

For a nonzero slope $a$ and intercept $b$, let $L$ count indices where $ai+b\in S_i$. Put $n=pt$, $c_A=\#\{i:A\in S_i\}$, $M=p(p-1)$ and $R=\sum_i r_i$. Then
$$
 \sum L=(p-1)n,\quad \sum L^2=pn+n^2-\sum_i s_i^2-\sum_A c_A^2.
$$
Distinct rows and distinct colors determine a unique such line. Cauchy–Schwarz bounds the sum of squared deviations from $t$ by $p^2 t(u-t)/u$. Centering the indicator of $L=1$ and applying Cauchy–Schwarz again yields
$$
 \frac R p \le C(t,u)=\frac{(p-1)p t(u-t)}{D(t,u)},\qquad
 D(t,u)=(p-1)u(t-1)^2+p t(u-t).
$$

Take $b(s)=p/(s-1)-p/(p-1)$ and $B(s)=b(s)$ except $B(2)=p-2$. When $u>t\ge3$, the tangent to $b$ at $t$ lies below $B$ for integer $s\ge2$, and
$$
 b(t)-b(u)-C(t,u)=
 \frac{p(u-t)^2(t+p-1)}{(t-1)(u-1)D(t,u)}>0.
$$
When $2\le t<3$, use the chord from 2 to 3 instead. The last displayed gap is increasing in $u$ since both $(u-t)/(u-1)$ and $(u-t)/D(t,u)$ increase. At $u=3$, $C(t,3)/(3-t)\le 2p(p-1)/(5p-3)<p/2-(p-2)/(p-1)$ for $p\ge7$.

Thus when some child loses a color, some child has $r_i<B(s_i)-B(u)$ and must lose a color. Keep one such child. When no colors are lost, all charges vanish and we keep every child. We spend a factor $p$ only when a color disappears. The charges telescope to strictly less than $p-s$, apart from an unchanged full palette, which is impossible for a final group by the odd-prime repetition lemma. This would give the proposed bound. Removing the prefix restriction is a separate open problem.
