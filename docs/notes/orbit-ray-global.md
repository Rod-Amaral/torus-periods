# Summing parity errors across distinct prime factors

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This local work follows v1.5.0.

Let $m$ be odd and squarefree, $n>0$, $p$ a prime greater than every factor prime of $m$, $\gcd(mn,p)=1$ and $d+3\le p+1$. Consider an uncolored cap of at least $m(p+1)-d$ points on the $mp$ by $np$ torus. Put
$$
D=d+\sum_{q\mid m,\ q\ {\rm prime}}2(q-1)q^2(d+2m/q).
$$

Either there are at least $p+1-D$ projected plane labels common to all $m$ columns, or for some $q\mid m$ and some residue class modulo $m/q$, there is a height digit mod $q$ containing at least
$$
\frac{p+2-2d-2q(d+2)}2
$$
points in every one of the $q$ columns in that class. In the first case these labels give a full colored packing on the $m$ by $n$ torus. See [the common label and transfer statements](../../proofs/Orbit/TorusFiveArborOrbitRayGlobal.lean).

To prove this fix $q$ and group columns by their residue modulo $m/q$. Within each slice the $q$ columns give a cap on a $qp$ by $q^{v_q(n)}p$ grid, by the earlier [slice lemma](../../proofs/Depth/TorusFiveArborPlusSlice.lean). Write $d_z$ for the deficit in slice $z$. Their sum is at most $d$. In the absence of the stated concentration the [parity bound](orbit-ray-parity.md) applies with $d_z$. Compare every column with one fixed column within the slice. The labels whose membership in the projected column sets varies cost at most $2(q-1)q^2(d_z+2)$ per slice. The [sum](../../proofs/Orbit/TorusFiveArborOrbitRayTravel.lean) over all slices costs $2(q-1)q^2(d+2m/q)$.

Remove all disputed labels from one initial projected column. Each remaining label propagates between columns with the same residue modulo $m/q$ for every $q$. Since $m$ is squarefree these moves connect all columns. See the [transfer along one prime](../../proofs/Orbit/TorusFiveArborOrbitRayExclude.lean) and [the final sum](../../proofs/Orbit/TorusFiveArborOrbitRayGlobal.lean).

The [targeted axiom audit](../../checks/targeted/orbit-ray-global-axioms.txt) covers ten named results across four incrementally checked Lean modules. Concentrated configurations remain open.
