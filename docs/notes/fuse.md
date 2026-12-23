# An obstruction from two branches at width 81

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> Research history. The [complete proof at 81](ternary-four.md) supersedes the earlier open cases. The [next two powers](full-proof-status.md) have separate results.

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

At this stage the two candidates for the least period at width 81 were $3^9=19\,683$ and $3^{10}=59\,049$. This note proves a new exclusion at the smaller height. It also describes an experimental search ending in 52 configurations. Lean proves every one of these 52 impossible. **Completeness of the search remains open in Lean.**

## Statement

We use the [necessary load conditions](width-eighty-one.md) on the compatible graph $(x,3z(x))$. Write the 81 inputs uniquely as
$$
 x=a+3i+9j+27k,\qquad a,i,j,k\in\{0,1,2\}.
$$
Fix an integer $P$. For $u$ modulo three, call an input color $u$ if $z(x)\equiv P+27u\pmod{81}$. Some inputs can be uncolored. Let $n_a(u)$ count the inputs of color $u$ in branch $a$.

Call a branch paired with singleton color $u\ne0$ if for each $i,j$ the three positions indexed by $k$ have colors $0,0,u$ in some order. Two branches $a,b$ may have different singleton colors $u,v$.

**Theorem.** Suppose $a,b$ are paired and the remaining branch $c$ satisfies $n_c(0)\ge9$. Suppose also that for each $s\in\{u,v\}$,
$$
 n_c(-s)>0,\qquad n_c(0)>9\quad\text{or}\quad n_c(s)>0,
$$
where the first inequality is required in both alternatives. These conditions are impossible. See [the theorem](../../proofs/Growth/TorusFiveFuseObstruction.lean).

## How to count directions

At a fixed input $x$ use $h$ for the index of the first differing input digit of another input $y$. Add weight $3^h$ to the class $(d,r)$ when
$$
 z(y)-z(x)\equiv 3^dr(y-x)\pmod {3^{h+d+1}}.
$$
Use $r=1,2$ at $d=0,1,2,3$ and all three residues at $d=4$. Each class has capacity 27. In particular at the final level the three classes together hold at most 81. A pair within a last triple ($h=3$) consumes all 27 units in one class. See [the load bound](../../proofs/Factors/TorusFivePeakSlots.lean) and [the exclusion of another contribution](../../proofs/Growth/TorusFiveFuseEarns.lean).

Take the two zeros in one last triple of branch $a$. They agree in output modulo 81. If they differ at digit 4, they consume a whole nonzero class at level one. But both classes already have a contribution from a singleton with the same $i$ and different $j$. For any desired nonzero slope $r$, take $j'=j+u/r$. At digit 5 the same argument works at level two, using the singleton at $i'=i+u/r$. Thus the zeros in each pair [agree modulo 729](../../proofs/Growth/TorusFiveFusePromote.lean).

Write their common output as $P+81e(i,j)+243f(i,j)$ modulo 729. The two next digits $e,f$ take values in the field of three elements. The pair either separates at digit 6, using a nonzero class at level three, or takes a full class at level four. Call the latter case locked.

## A branch must use all three values of e

At the zero pairs of branch $a$, inputs outside that branch make a [fixed contribution](../../proofs/Growth/TorusFiveFuseMatch.lean) at level three given by
$$
 B(r)=n_b(r(b-a))+n_c(r(c-a)).
$$
The total contribution at level four from these inputs is $R=B(0)\ge27$. The two differences $b-a,c-a$ are opposites. Choose $r\ne0$ so $-r(b-a)=v$. Then $B(-r)>9$, since there are nine singletons of color $v$ and $n_c(-v)>0$. Also if $B(r)=0$, then $R>27$. Write $d=B(r)$.

For an anchor $(i,j)$ put $w=e(i,j)$. Define the following counts.

* $m$ counts positions of color $w$ in row $i$ of the array $e$, and $h$ counts those also sharing $f(i,j)$.
* $C$ counts positions of color $w$ in the two other rows combined.
* $S$ counts positions in row $i+1$ of color $w+r$ and in row $i-1$ of color $w-r$.

At level three every same-row position with $e=w$ and a different $f$ contributes 18 units in one nonzero class. The class for $-r$ has less than 18 free. Each position counted in $S$ adds 6 to the other class. Thus
$$
 d+6S+18(m-h)\le27 .
$$
If $d+6S>0$, both nonzero classes have contributions and the pair is locked. The final level therefore satisfies
$$
 R+6C+18(h-1)+27\,\mathbf1_{d+6S>0}\le81.
$$
A locked pair also needs a slope $s$ for which no position with $e=w$ in row $i+1$ has second digit $f(i,j)+s$, and no such position in row $i-1$ has second digit $f(i,j)-s$. Otherwise that position also contributes to the class taken by the pair. See [the point calculations](../../proofs/Growth/TorusFiveFusePair.lean), [the sums](../../proofs/Growth/TorusFiveFuseBudgeted.lean), [the unused slope](../../proofs/Growth/TorusFiveFuseHole.lean) and [the two inequalities](../../proofs/Growth/TorusFiveFuseLedger.lean).

Suppose some value of $e$ never appears. For each value $w$ in use, one of the two neighboring rows has at least $3-S$ entries equal to $w$. Hence $C+S\ge3$.

1. If $h=3$ the final inequality forces $d=S=0$. Then $C\ge3$ and $R>27$, impossible. If $m=3$, every position in that row has $h\ge2$ by the first inequality, forcing all three $f$ values to agree. Hence $m\le2$.
2. Every row now contains both available values of $e$. Thus $C\ge2$ and $S\ge1$. All pairs are locked and $h=1$ by the final inequality.
3. For the majority in a row $m=2$, so $S\le1$ by the first inequality. This majority occurs at least twice in another row. With three rows all majorities must coincide.
4. For this common majority, the two positions in each row have different $f$ values. Each other row has exactly one unused $f$ value for this majority. A line through the two unused values in those two rows has a unique intercept on our row. The two different $f$ values there would both have to be that intercept.

This contradiction proves that $e$ uses every value. See [the local counts](../../proofs/Growth/TorusFiveFuseBudget.lean) and [the intercept argument](../../proofs/Growth/TorusFiveFuseCover.lean).

## Two branches cannot coexist

At least one pair in branch $a$ is locked. Otherwise $S=0$ at every position. In the array $e(i,j)-ri$, the sets of values on the three rows must then be disjoint, so each row is constant. If two rows differ in their original $e$ values, each position on one row sees all three on the other along slope $-r$. That costs $18$ in a class with less than $18$ free. Thus the array would be constant throughout, contradicting coverage. See [the change of coordinates](../../proofs/Growth/TorusFiveFuseRotate.lean).

Interchange $a,b$ to get the same conclusions on both sides. A locked pair on one side consumes all capacity in some final class $s$. For that class the required $e$ value across the two sides is obtained by adding $s$ times the difference of the branch coordinates. The other side contains this value and contributes to the same class. This proves the theorem.

## Computational experiment

The [earlier analysis](constant-trit.md) forces one fixed first output digit. The second is constant or has one exceptional input residue modulo nine. In the latter case we use the [agreement of the two ordinary rows of the exceptional branch](../../proofs/Growth/TorusFiveNextPair.lean) through the third digit. Remove the exceptional nine inputs after recording their level-one charges. The search uses translations of input digits and translation and sign of the output digits to place the exception last.

The [program](../../experiments/fuse81scan.cpp) modifies the [previous search](../../experiments/full81.cpp). For inputs with a common output prefix up through digit 3, it tests each first-input branch separately. At the final level the other branches must supply a known total. At points sharing output digit 4 in the chosen branch the split of this total between directions is common. The program allows that split to be chosen independently for each such digit and branch. This drops consistency conditions across branches.

The [constant case](../../experiments/fuse81common.log) gave zero surviving records. The [exception case](../../experiments/fuse81exception.log) reached 52 distinct records. Each record lists nine triples of counts for each of the three branches. A word 210 means two positions with color zero, one with color one and none with color two. The [Lean check](../../proofs/Growth/TorusFiveFuseRecords.lean) applies the theorem to these exact 52 arrays. It allows opposite singleton colors, which occur in eight records.

To repeat the experiment in PowerShell, compile with GNU C++ in C++20 mode and run both cases.

~~~powershell
g++.exe -std=c++20 -O2 fuse81scan.cpp -o fuse81scan.exe
.\fuse81scan.exe 0
.\fuse81scan.exe 1
~~~

Both runs must finish normally. A limit, an unhandled terminal record or an unresolved case requires investigation. Ordering among equivalent cases can depend on the compiler. This program shares code and reductions with the earlier experiments. Its enumeration, symmetry reductions and caching have no formal completeness proof here. None of the Lean theorems use its output as an assumption.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and search code are under the [MIT license](../../LICENSE).
