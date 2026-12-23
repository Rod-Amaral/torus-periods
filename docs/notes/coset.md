# Adding binary configurations and separating the prime labels

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $N=2^A$, $A\ge2$, and $H=N^2/2$. A full configuration on a torus of width $m$ is a set of $2m$ distinct points with no three on the image of an integer line. The first binary height supporting full size at width $N$ is $H$.

## An addition law at the first binary height

Every full configuration on $N$ by $H$ has one point at each position $(e,x)$, where $0\le x<N$ is the column and $e$ is the parity of the height. Record the height at each position as a vector $Y$ in $(\mathbb Z/H)^{2N}$.

**Theorem.** For any three such vectors, the coordinatewise combination $Y_1+Y_2-Y_3$ gives another full configuration. In particular all these vectors form one coset of an additive subgroup. Its size is $2^{7N/2-6}$ by the [binary counting theorem](binary-configurations.md). See [raw_lin and coset](../../proofs/Growth/TorusFiveCosetGroup.lean).

To prove the addition law, write the heights of parity $e$ as $e+2Z(x)$. The earlier classification describes the possibilities for $Z$ independently at each parity. Prove a slightly stronger assertion with affine combination $Z_1+Z_2-Z_3+c$ for an arbitrary integer $c$. At $N=4$ the functions have the form $u+(v-u)x+2\lfloor x/2\rfloor\bmod 4$. Their common nonlinear term survives the combination, which proves [the base case](../../proofs/Growth/TorusFiveCosetBase.lean).

For $N\ge8$, write $Z(2x+i)=s_i+4Z_i(x)$ for $i=0,1$. The two residues $s_i$ between zero and three have opposite parity. Combine the three sets of residues at each $i$ and add $c$. The residues of the answers modulo four still have opposite parity. Each quotient on division by four is a constant on that half, so use it as the new $c$ in the [induction](../../proofs/Growth/TorusFiveCosetLayer.lean). This accounts for carries even for negative values.

## An exact test combining two different grids

Let $p$ be an odd prime and $n$ a positive odd integer. For $2Np$ proposed points on the $Np$ by $Hpn$ torus, write
$$
r=x\bmod p,\qquad u=y\bmod p,\qquad
s=(y\bmod2,x\bmod N).
$$
Use $s$ for the binary position. Different $u$ are called labels. For a function $g:\mathbb F_p\to\mathbb F_p$ retain the points satisfying $r=g(u)$ and project to $N$ by $H$.

**Theorem.** The proposed points form a full configuration if and only if all three conditions hold.

1. For each binary position $s$ there is exactly one point for each $r$. Their label $u$ is fixed at that position.
2. The binary projection is full when $g$ is identically zero and whenever $g$ changes from zero at one label. These are $1+p(p-1)$ choices in all.
3. For each fixed label $u$, replace $(x,y)$ by $(x,\lfloor y/p\rfloor)$ on the $Np$ by $Hn$ torus. This list must have no collinear triple of distinct indices.

The result is [separate_iff and separate_sets](../../proofs/Growth/TorusFiveCosetResult.lean). The second test in Lean uses the binary height vectors above. The first test ensures a unique point at each binary position after selection. The third uses indices because two original points can have the same image on smaller grids.

For example, at $N=256$, $p=19$, $n=361$, this is a test of 9,728 points at width 4,864 and height 224,755,712. There are 343 prescribed binary selections. The result gives no decision yet on the existence of such points. Such a configuration is necessary for the odd exponent of the least period to be three by the [amplification test](transition.md).

## Why all selections work

The projection and finite period method starts from [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). For $g(u)=tu+c$, the points selected on the odd rectangle already lie on one line. The binary projection has no collinear triple. For fixed $t$ all $p$ choices of $c$ together partition the $2Np$ points and each gives at most $2N$, so each gives exactly $2N$.

On the binary grid extend any line to a [maximal direction](../../proofs/Growth/TorusFiveBraidExtend.lean). For a long direction each affine selection has two points on every line. For the other directions, equality in the binary direction count forces each affine selection to have zero or two on each line. These facts apply for arbitrary odd height factor on the $p$ grid. See [the pairing proof](../../proofs/Growth/TorusFiveBraidRays.lean).

Thus on one such line the field points $(r,u)$ obey the [pairing rule](paired-lines.md). If more than one label occurs, there are exactly two, each occurring once for every $r$. If just one label occurs, fixing $r$ retains at most two points. Consequently an arbitrary $g$ retains at most two on every binary line. The $p$ translates $g+c$ again partition the points. Every one gives full size. See [the independent selection theorem](../../proofs/Growth/TorusFiveBraidChoice.lean).

This proves the second test. It also proves the first, since two different labels at one binary position could be selected simultaneously. Counting the positions at each $r$ gives existence and uniqueness. See [decoding the binary position](../../proofs/Growth/TorusFiveCosetDecode.lean) and [the bijection](../../proofs/Growth/TorusFiveCosetCopy.lean).

## Why the short list suffices

Consider an arbitrary $g$. Begin with the zero selection. For each $u$ add the height vector of the selection changing only at $u$ to the desired $g(u)$, then subtract the vector for the zero selection. By the addition law every step gives a full binary configuration. By the first condition, each difference vanishes outside its own group of positions. The final vector therefore gives precisely the selection by $g$. This is [the combination argument](../../proofs/Growth/TorusFiveCosetSeparate.lean). For fixed starting configuration the permissible changes in different label groups can be tested independently.

Finally suppose a triple were collinear on the original grid. If its three labels coincide, vertical division preserves collinearity in both directions. This gives condition 3 and excludes the triple under that condition. If the labels differ, reduction of a line to the prime plane expresses $r$ as an affine function of $u$ on the triple. Its three points would survive a binary selection, which is impossible. See [vertical division](../../proofs/Growth/TorusFiveBraidDivide.lean) and [the equivalence](../../proofs/Growth/TorusFiveBraidFactor.lean).

Lean code is licensed under MIT. Notes are licensed under CC BY 4.0.
