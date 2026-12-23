# A stronger obstruction from the first binary split

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let p,q be prime, q≥17, p≥12q+4, t=p+1, B=q^b where b=clog_q(t), g=B−t, and 2K the first binary power at least qt. Define

    T = max(0, qt−(q+1)g + ceil(2g/(q−1))).

Then

    K<T implies L(2qp)=2K p² q^(b+2).

Thus a whole extra interval is determined beyond `orbit-ray-weigh.md`. A concrete case is p=3,457 and q=17. Here K=32,768 and g=1,455, so T=32,778. In Lean,

    L(117,538) = 1,112,047,393,740,750,848.

For each fixed q and each N≥1 some single pair K,B supports N primes p>N satisfying `SeamData` and

    qt + N < K + (q+1)g     and     K + N < T.

The arguments in `orbit-ray-weigh.md` bounding each prime exponent also apply with this larger T. In particular if T exceeds the first binary power at least t, then p² 2^clog₂(T) q^(b+2) divides the period and the q-exponent is exact.

## Moving singletons

The weighted count previously charged q+1 binary heights to a prefix with one row i on side x opposite q rows on side y. Assume the x row stays in this prefix, and changes the last slot digit across the q columns. The y rows are fixed in the last slot digit, and include label i. Let D be the digit of that fixed i row. The moving row uses D at least once by the earlier synchronization argument.

1. Find the first binary digit where the labels in the full group cease to agree. At each column the two sides of each label still agree at this digit. For every other label j its digit is constant across all columns. It equals the digit of i at every column where the moving i row uses a value different from D. To see this, select one side of each point by adding a constant to the binary digit. This puts all selected points on one binary line. Select j on side y. Since j is outside the prefix on side x while i always stays inside, j must be selected on y at every column. The two-row rule then forces i to have a single selected q-digit. This can only be D, since some column has D on both sides.
2. Select all points of i in the sheet containing those fixed j rows. Their last q-adic digits form a full graph arc. It uses y values except at a nonempty set P where the binary digit of i separates from that common digit, and uses x values there. If at least three y values remain, the graph equals the original y parabola, since a full graph arc over a prime field of odd order is quadratic.
3. For each binary value of i on x, its columns all use one q-slot digit. Their points make an arc whose joining lines avoid the full opposite graph arc in that digit. Through any one of these points, the other points in the class give distinct slopes, disjoint from the slopes to the q−1 opposite points with different first coordinate. A slope to the opposite arc occurs at most twice. The class therefore has size at most (q+3)/2.
4. If there are just two binary values on x, they must separate at that first binary split, so each class has size between (q−3)/2 and (q+3)/2. Step 2 forces agreement on P. Each such column must use a distinct binary value, by combining two points on x with a coinciding point on y. This contradicts the monochromatic class P. Thus there are at least three binary values on x. They all belong to the prefix's pool because the two copies of i stay in the prefix.

There is a stronger structural conclusion. The mixed graph in step 2 agrees with the y parabola **for every size of P**. We proved a variant of the earlier coincidence theorem in which mixed triples need only be excluded at columns where the projected arcs differ. Its binary coloring proof uses only those columns. For the mixed graph those columns all belong to P and hence use genuine x points, so the variant applies. As a result |P|+1 values on x and q−1+|P| values on y are reserved. If the combined cost is only q+3, then the x row has D at column zero and nowhere else, and uses exactly three binary values in all. This last case remains an obstruction to improving the local estimate further.

## Summation over the prefix tree

Let U be the binary height of a board and B the number of q-slot choices. For a common q-prefix with M slots underneath it, write s for the sum of row counts on the two sides and C for the sum of assigned binary heights. The strengthened inequality is

    (q−1)(2q+1)s + 4M ≤ (q−1)(C+2(q+1)M) + 2s.

When M=q, the only new tight case is s=q+1 with a moving singleton, and the previous section gives C≥q+3. If M≥q² and one side has at most two rows, then s≤M+2 suffices by arithmetic. Otherwise each side has at least three rows and each next digit is constant on its row. Partition into the q children and add their inequalities. The assigned heights of disjoint children are disjoint, and the parent contains them all. This induction ensures that at M=q even singleton rows are known to stay in their prefix. At the root M=B, s=2t and C≤2U. The result is

    (q−1)qt + 2(B−t) ≤ (q−1)(U+(q+1)(B−t)).

## Lean verification

The files have prefix `TorusFiveArborOrbitRayShed` and namespace `Torus.Duplex.Ridge.Peel`. The basic singleton obstruction is `Single.three` in `ShedThree`. For the complete first-split rigidity see `coincide_regular` in `ShedClose`, `Fork.all` in `ShedWhole`, and `Single.minimal` in `ShedMinimal`. The recursive count is `total` in `ShedAll`. See `least_at` and `least_clog` in `ShedWidth` for full periods, `many` in `ShedMany` for the infinite family, and `raises` and `upper_or_exception` in `ShedRaise` for the coupled exponent bounds. The 33 modules passed targeted checks with warnings as errors. All 89 named theorem checks reported only standard Lean axioms, recorded in `orbit-ray-shed-axioms.txt`.
