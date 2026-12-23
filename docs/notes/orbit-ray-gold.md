# Six centers from quaternion rotations

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Least-period result

Use `SeamData` from [Seam](orbit-ray-seam.md). Thus p and q are prime, q≥17, t=p+1, B=q^b, K=2^(a+1), g=B−t≥0, X=qt−K>0, 10B≤11t and p≥129(X+8q)+257.

Whenever $q\equiv-1\bmod 60$, we have
$$
  X\le(q-1)g+6\left\lfloor\frac{g}{q-1}\right\rfloor
   \quad\Longrightarrow\quad L(2qp)=p^2 K q^{b+2}.
$$
This least period divides every period for the full height sequence. For each such q and every N≥1, some pair K,B supports N primes p>N meeting all the conditions as well as
$$
  X>(q-1)g+4\left\lfloor\frac{g}{q-1}\right\rfloor+N.
$$
At q≡119 modulo 120, [Prism](orbit-ray-prism.md) already gives the same sufficient bound. At q≡59 modulo 120 this improves the earlier three-center construction. These statements extend the q=59 example in [Triad](orbit-ray-triad.md). They leave open how far the transition can continue.

## Construction over the golden integers

Use a primitive fifth root of unity x in an algebraic closure of $\mathbb F_q$. The sum $x+x^4$ is fixed by the q-power map, so $z=2(x+x^4)+1$ satisfies $z^q=z,\ z^2=5$. Euler's criterion shows 5 is a square in the base field. Take $\phi\in\mathbb F_q$ satisfying $\phi^2=\phi+1$, put $\theta=\phi-1$, and choose c,d with $c^2+d^2=-1$.

Write down the following 60 quaternions up to overall sign, before substitution, using the same symbols in $\mathbb Z[\phi]$.

* Coordinate vectors with sole nonzero coordinate 2.
* The sign choices of (1,1,1,1).
* Even coordinate permutations of $(0,\pm1,\pm\phi,\pm\theta)$ with independent signs.

The six selected pure quaternions have imaginary vectors
$$
 (2,0,0),\quad (0,2,0),\quad (1,-\phi,\pm\theta),\quad
 (\theta,1,\pm\phi).
$$
The icosahedral rotation group suggested this list. The proof uses a finite certificate of multiplication and coloring, so no finite-subgroup classification is needed. The first entry in the list of 60 is the scalar 2. Left multiplication by each of the six followed by division by 2 up to sign gives an involutive permutation of the list. The table contains a coloring by 0,1,2 with each such edge bichromatic, all neighbors of the first vertex colored 1, and a path from every vertex to the first of length at most four. The norm squared of every quaternion is 4. Every triple of selected imaginary vectors has determinant in $\{\pm4,\pm4\phi,\pm4\theta\}$.

## A free action on the projective line

Send a quaternion $(a,x,y,z)$ to the matrix
$$
 \begin{pmatrix}
 a+cy+dz&x+dy-cz\\
 -x+dy-cz&a-cy-dz
 \end{pmatrix}.
$$
The matrix map preserves products. Each matrix in the list has determinant 4, and dividing it by 2 gives trace a and determinant 1. Except for the first vertex, $a\in\{0,1,\phi,\theta\}$. A rational fixed point of the projective map would give $\lambda\in\mathbb F_q$ satisfying $\lambda^2+1=a\lambda$. This forces respectively $\lambda^2=-1,\ \lambda^3=-1,\ \lambda^5=-1,\ \lambda^5=1$. In all cases $\lambda^{60}=1$, hence $\lambda^2=\lambda^{q+1}=1$ and $a^2=4$, impossible.

The 60 images of any point of the projective line are distinct. If two agree, follow a path from the first of their vertices back to the scalar using the six left multiplications. The other vertex follows the same sequence of permutations, so a nontrivial vertex fixes the original point. The contradiction gives injectivity. Closure of each such set of 60 images under the six edge permutations and reachability of every vertex give a partition into orbits. Choose one representative in each orbit, using infinity in its own orbit. Transfer the tabulated coloring from the 60 images of each representative.

## The secant rule

Each selected matrix has trace zero and lower left entry C≠0, since infinity is never fixed. After scaling by $1/C$ it has form
$$
 \begin{pmatrix}u&-f\\1&-u\end{pmatrix}.
$$
Use $(u,f)$ as the chosen center. The image of infinity is u, so all six active columns are distinct and have color 1. The homogeneous map from pure quaternion coordinates to $(Cu,Cf,C)$ has determinant $-2(c^2+d^2)=2$. The finite determinant certificate therefore prevents three centers from being collinear. A joining line through $(v,v^2)$ would force two of the six projective images of v to coincide. Any secant of the parabola through one center joins points interchanged by that projective map, so they receive different colors.

This verifies a `Triad.Scheme` with six centers. Applying [Triad](orbit-ray-triad.md) gives the period statement and the prime clusters.

## Verification

The 16 local modules from `TorusFiveArborOrbitRayGold` to `TorusFiveArborOrbitRayGoldExact` passed targeted checks with warnings as errors. `GoldTables` and `GoldCheck` verify the finite quaternion and graph tables by kernel reduction. The main declarations are `Torus.Duplex.Gold.six`, `least` and `many`. The [axiom audit](../../checks/targeted/orbit-ray-gold-axioms.txt) of 83 named statements used only standard Lean axioms.
