# Three necessary patterns at width 729

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> For the later criterion without a decomposition assumption, see [Choosing the last digit](ternary-extension.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

[Two possibilities remain](../../proofs/Geometry/TorusFiveArborNineTimes.lean) for the least period at width 729. The smaller value $3^{14}$ works exactly when a compatible graph $(x,3z(x))$ on 729 inputs exists at this height with no three points on a line. Otherwise the period is $3^{15}$.

## A necessary test

Read base-three digits starting at the units place. Sort the inputs by their first digit $i$ and second digit $j$. Each of the three rows has 243 inputs, divided into three cells of size 81. Outputs below refer to $z(x)$ before multiplication by three.

The [combined theorem common729](../../proofs/Geometry/TorusFiveArborSixthCommon.lean) proves that a graph for the smaller candidate must satisfy at least one of the following.

| Pattern | Required agreement |
| --- | --- |
| Two rows | All 486 outputs in two entire rows agree modulo 27. |
| Eight cells | All 648 outputs outside one cell agree modulo nine. |
| Four cells | All 324 outputs in four cells agree modulo 243. Each of two distinct rows supplies two cells. |

These are necessary conditions. No one of the three has been excluded by this theorem, and the theorem supplies no construction. The [first version](../../proofs/Geometry/TorusFiveArborReachStrong.lean) specific to 729 forced agreement modulo 81 across the four cells. A more general theorem forces agreement modulo 27 between the two pairs, with agreement modulo 81 inside each pair. This general version [threeShapes](../../proofs/Geometry/TorusFiveArborShapes.lean) applies at width $3^{a+2}$ and height $3^{h_a+4}$ whenever $a\ge 2$ and $h_{a+1}\ge h_a+2$, where $L(3^a)=3^{h_a}$. Here $a=4$ and the inputs to the proof are $h_4=10$ and $h_5=12$.

## Why the smaller widths matter

Fixing an input digit and removing it reduces the available height exponent by one. If every pair of outputs gains an extra digit of agreement over the inputs, one may [divide out another output digit](../../TorusFiveMinimum.lean). Call such a graph quiet. If the lowest output digit varies, every child graph is quiet by the [direction bound](../../TorusPencilHeight.lean).

After removing two input and four output digits the remaining graph has width 81 and height exponent ten, exactly the minimum. At any minimum of this kind each nonzero direction at level zero uses its entire capacity somewhere. For a direction at level $d$, a partner whose input difference has order $b$ contributes $3^b$ if the output difference has order $b+d$ and the leading ratio is the prescribed direction. See [the definitions and bound](partial-directions.md).

In particular, once a cell has used up that whole capacity, an outside point cannot make an extra contribution in the same direction at the point where it is full. An outside contribution determined by the fixed digits of the cell would persist at every input in the cell, so this rules it out.

## If the units digit varies

Two rows must have the same lowest output digit by [the repeated digit lemma](../../proofs/Factors/TorusFiveWeaveActive.lean). Each row is quiet after restriction. The [next digit lemma](../../proofs/Growth/TorusFiveTrioEqual.lean) and $h_5=12$ force the repeated rows to agree through the second digit.

Suppose that, after removing two output digits from one of those rows, the next digit varies. Every child of that reduced row is quiet. Thus every cell of this row can be reduced to the minimum at width 81. Fix an outside point from the other row. Any difference at the third digit would consume capacity at level two in the original graph, forbidden by the preceding argument. This would force every cell to have the same third digit as that point. Hence the row is constant through the third digit. The same holds for the other row. Applying the next digit lemma again makes the two values equal. See [the general argument](../../proofs/Geometry/TorusFiveArborMirror.lean) and [the specialization](../../proofs/Geometry/TorusFiveArborTwin729.lean).

## If the units digit is constant

The second output digit gives each cell a color. Each row has a repeated color. Say a row varies when it has two different colors.

* When a row is constant, a repeated color of any other row must be its color. A different repeated color would use at least two of the three units of outside capacity in a direction that can use at most half the total. The latter bound uses $h_5=12$. Thus with at most one varying row all but at most one cell have the same color. See [fixedColor](../../proofs/Geometry/TorusFiveArborThreeRows.lean) and [isolatedRow](../../proofs/Geometry/TorusFiveArborFourCells.lean).
* With two or more varying rows, two of them share a repeated color. This follows from the previous observation if a constant row exists. Otherwise, three distinct repeated colors would form a permutation of the three digits and hence an affine line of nonzero slope. In the corresponding direction the other two rows would charge at least four units against a capacity of three. See [repeatedTwice](../../proofs/Geometry/TorusFiveArborThreeRows.lean).

Consider either of the two varying rows. Every cell sees a different color in the other varying row. This gives a positive outside contribution at level one. Each cell is quiet after the two input restrictions, and [the outside contribution forces it to be quiet again](../../proofs/Geometry/TorusFiveArborCell.lean) after division. Its outputs are therefore fixed modulo 81. The resulting graph is at the minimum for width 81.

A point from the other row of the same color must agree with the cell through three digits by [entryShare](../../proofs/Geometry/TorusFiveArborCellFill.lean). Hence all four cells of the repeated color agree through three digits. Within either row the next digit lemma then forces the two cells to agree through four digits. See [entryFour](../../proofs/Geometry/TorusFiveArborCellFour.lean) and [twoPairs](../../proofs/Geometry/TorusFiveArborFourCells.lean).

There is also a stronger [within-row statement](../../proofs/Geometry/TorusFiveArborTwoRows.lean) for colors absent from the other varying row. Both other colors then occur there, ruling out internal contributions at level one in either direction. The same four-digit agreement follows.

## Why the four cells agree on the fourth digit

Here we use the [stronger direction bound](gap27.md). Suppose the two pairs in different rows have different values modulo 81. At level three, every input in either cell in the first pair sees 162 outside points in the same nonzero direction $r$ from the other pair. The slope digit depends only on the two row indices and the two fourth digits.

Restrict to the first row and denote its reduced output by $Z$. The capacity is 81 per direction. Each of its two selected cells has level-three load at most $(243-162)/3=27$ in direction $r$. In each selected cell two quiet divisions are available after fixing the next input digit. This gives a width-81 graph $w$ at height exponent ten. Its level-one load in direction $r$ is at most nine. Its first output digit must vary, as a constant first digit would require a load of at least $27/2$ somewhere by [the half-capacity bound](../../proofs/Factors/TorusFivePeakGap.lean).

Split the cell into three groups of 27 inputs. Since the first digit of $w$ varies, each group is quiet after restriction. The bound of nine above forces a second quiet division, since in the once-divided graph the load in direction $r$ at level zero is at most three out of nine. The [resulting graph](../../proofs/Geometry/TorusFiveArborReachBase.lean) is at the minimum exponent seven for width 27. In the $Z$ coordinates each of these groups now agrees internally modulo $3^6$.

In the first cell choose two groups with the same first digit of $w$, so they agree modulo $3^4$ in $Z$. There must be a group of the second cell with this same value modulo $3^4$. Otherwise the second cell uses the two remaining digits, since its own reduced first digit varies. One of these two digits would see all 54 inputs of the chosen groups in direction $r$ at level three. This contradicts the upper bound of 27. See [the split](../../proofs/Geometry/TorusFiveArborReachSplit.lean) and [the comparison](../../proofs/Geometry/TorusFiveArborReachClash.lean).

Thus we have three agreeing groups. At the minimum exponent for width 27, every nonzero level-zero direction is full somewhere. It follows that the matching group in the second cell must agree with each chosen group through one more digit, modulo $3^5$ in $Z$. A difference there would contribute at level four, adding to a full direction. This is [Deep.extra](../../proofs/Geometry/TorusFiveArborReachShare.lean).

Now look at levels four through seven in the first row. The total capacity is $9\cdot81=729$, including the final zero direction. At some input of the first chosen group the internal load plus the necessary gaps requires at least $9(54+16)=630$ units. Here 54 is the required total load at width 27, 16 is the new gap, and nine is the weight multiplier from two restrictions. Thus at most 99 units remain for outside charges. See [Deep.budget](../../proofs/Geometry/TorusFiveArborReachBudget.lean).

The other chosen group contributes $3\cdot27=81$ of these units. Its first differing input digit has index one and the outputs agree modulo $3^5$. The matching group in the second cell contributes another 27, since its first differing input digit has index zero. These charges count at least once in the indicated levels by [the late-direction estimate](../../proofs/Geometry/TorusFiveArborReachLate.lean). This requires 108 units where only 99 are available. With the old gap of 15, the allowance would have been exactly 108.

This contradiction proves [fourth729](../../proofs/Geometry/TorusFiveArborReachFour.lean). Combining the cases gives [strong729](../../proofs/Geometry/TorusFiveArborReachStrong.lean).

## A fifth digit inside each pair

[The stronger result five729](../../proofs/Geometry/TorusFiveArborReachFive.lean) adds a condition to the four-cell case. **In each pair separately, at least 135 of 162 outputs agree modulo 243.** All 81 in one cell agree with at least two groups of 27 in its partner. The fifth digit could still differ from one pair to the other.

Use $Z$ for the restricted row as above. Write $w_j,w_t$ for its two graphs at width 81 and height exponent ten. Their lowest digits describe the fifth output digit in the original coordinates, up to a change of origin. Suppose both vary.

1. For each group of 27 in one cell there is a point in the other cell whose fifth digit differs. At level three of $Z$ this uses a positive amount in one nonzero direction throughout the group. In that direction the load at level one of $w_j$ is strictly less than 27. The first quiet division follows from variation. The strict inequality gives [the second quiet division](../../proofs/Geometry/TorusFiveArborReachEntry.lean), so each group reduces to the minimum at width 27. This argument allows the direction to depend on the group.
2. Take two groups with the same lowest digit of $w_j$. If the other cell has this fifth digit anywhere, the earlier 108 versus 99 contradiction applies. Otherwise it uses both remaining digits. Hence each nonzero direction has positive outside load at the selected groups at level three of $Z$. If the groups differed at the following digit of $w_j$, one group alone would fill a whole direction there in the other. Each of its 27 points would contribute three units. Thus [the two groups agree](../../proofs/Geometry/TorusFiveArborReachNearby.lean) through two digits of $w_j$.
3. Return to the entire graph and count over levels four through seven. The nine directions have total capacity $9\cdot243$. At some input the internal load and gaps need at least $27(54+16)$ units. Thus [at most 297 remain](../../proofs/Geometry/TorusFiveArborReachGlobal.lean). The second group contributes at least $9\cdot27=243$, owing to the two shared digits of $w_j$. A single matching cell in the other row contributes at least 81, since all four selected cells already agree modulo 81. This needs 324, exceeding 297. Consequently [at least one of the two cells has a constant fifth digit](../../proofs/Geometry/TorusFiveArborReachStill.lean).
4. The partner cell contains a pair of groups with the same fifth digit. If that digit differed from the constant one, those 54 points would leave at most $(81-54)/3=9$ units for one direction at level one in the constant cell's reduced graph. The half-capacity bound requires at least $27/2$ somewhere. This [forces agreement](../../proofs/Geometry/TorusFiveArborReachFifth.lean) and gives $81+54=135$.

## Closing the last group in each pair

[The next theorem paired729](../../proofs/Geometry/TorusFiveArborFifthPaired.lean) strengthens 135 to **all 162 outputs in each pair**. Each pair agrees modulo 243 internally. The pairs agree with each other modulo 81. Their fifth digits could still be different.

### What an exception would force

Use the original output digit numbering from zero. Suppose a selected pair in row $i$ has a fifth-digit exception. Call the constant cell $t$ and the varying cell $j$. Two groups $k,u$ of 27 inputs in $j$ share the value of $t$. The third group has a different fifth digit. As in the preceding proof, write $Z$ for the restricted row and $w_j,w_t$ for its two width-81 graphs.

The exceptional group has a contribution at level three of $Z$ from $t$. The same two divisions as before reduce that group to width 27 at the minimum exponent seven. The two nonzero directions at level zero there fill somewhere. This time compare to the entire graph, where they fill at level four. [Every one of the 162 selected points in the other row](../../proofs/Geometry/TorusFiveArborFifthSingle.lean) agrees with the exceptional group through four digits. A difference at the fifth digit would charge a full direction. Thus the other pair takes the exceptional fifth digit throughout.

At each of the 135 ordinary points, those 162 points now charge the same nonzero direction $r$ at level four. In $Z$ the load at level four in direction $r$ is therefore [at most 27](../../proofs/Geometry/TorusFiveArborFifthRemote.lean), since $(243-162)/3=27$. Write $s$ for the other nonzero direction.

### The two groups of 27

Restrict $w_j$ to group $k$ or $u$ and divide out one extra digit, possible because $w_j$ varies at its lowest digit. Each [new graph $V$](../../proofs/Geometry/TorusFiveArborFifthLane.lean) has width 27 and exponent eight. Its level-one load in direction $r$ is at most three, by the previous 27 bound and two factors of three. Its lowest digit must vary by the half-capacity bound, since $8=7+1$. This digit is the seventh of the original output. Restricting $V$ once more and dividing out two extra digits gives a graph of width nine and exponent five.

The groups $k,u$ each have a constant sixth digit. They [share that digit](../../proofs/Geometry/TorusFiveArborFifthTie.lean). A difference would fill a direction at level one of $w_j$ from the other group alone. That would make the corresponding level-zero direction empty in $V$, forcing $V$ to be quiet, in contradiction to variation of its lowest digit.

Some outputs of cell $t$ must differ from this sixth digit. Otherwise $w_t$ would have two constant digits, and its load in direction $r$ at level two would have to reach at least $27/2$ somewhere, exceeding $27/3=9$. For a differing output in $t$, the 54 partners in $k,u$ all charge the same direction at level four of $Z$. This direction [must be $s$](../../proofs/Geometry/TorusFiveArborFifthTwo.lean), since $54>27$. Reversing the two points preserves the slope. Denote the number of such differing outputs by $e>0$.

### A second count at width nine

In the graph $V$ for $k$, the level-one load is strictly below nine in both directions. The restriction on $r$ already gives this, and in direction $s$ at least $e$ units have been used in $Z$ by cell $t$. See [the two charges](../../proofs/Geometry/TorusFiveArborFifthCharge.lean). Two of the three groups of nine in $V$ have the same lowest digit. They agree on the following digit too, since a difference would use a full direction at level one in $V$.

Count the seven directions at levels five to seven of $Z$. They have total capacity $7\cdot81=567$. Inside a selected group of nine at some input the required load is 12 and the gap is at least five by the [width-nine bound](../../proofs/Growth/TorusFiveTrioHeight.lean). Its weight multiplier in $Z$ is 27, leaving [at most $567-27(12+5)=108$](../../proofs/Geometry/TorusFiveArborFifthBudget.lean). The second group of nine uses at least $9\cdot9=81$. The $81-e$ points of $t$ with matching sixth digit contribute at least once each. Hence $81+(81-e)\le108$, giving [at least 54 differing outputs](../../proofs/Geometry/TorusFiveArborFifthBig.lean).

At the 54 ordinary points of $j$, the load in $Z$ available from within $j$ in direction $s$ at level four is therefore at most $81-54=27$. The corresponding allowance in direction $r$ was already 27. In $w_j$ this leaves at most nine in either direction at level two. Choose a repeated lowest digit of $V$ for $k$, carried by 18 inputs. The lowest digit of $V$ for $u$ varies, so some input there has a different digit. At that input the 18 partners all contribute to the same direction at level two in $w_j$, [contradicting the bound of nine](../../proofs/Geometry/TorusFiveArborFifthImpossible.lean).

This rules out a fifth-digit exception in either selected pair. It leaves all three patterns in the original decision problem open.

## Matching the fifth digit across rows

The [combined theorem common729](../../proofs/Geometry/TorusFiveArborSixthCommon.lean) gives **one common residue modulo 243 for all 324 selected outputs**. The argument below addresses the possibility left by the preceding step.

Suppose two selected pairs in distinct rows have different fifth digits. Focus on the two cells in the first pair and use $Z$ as before. Every point in these two cells sees 162 outside points in the same nonzero direction $r$ at level four. The load of $Z$ at level four in that direction is therefore at most 27 throughout both cells.

### Three parallel lines

In either cell the [reduced graph $w$](../../proofs/Geometry/TorusFiveArborSixthSheet.lean) at width 81 has constant lowest digit and load at most nine at level two in direction $r$. Call the next digit its color. This is the sixth original output digit up to an additive constant. Divide the 81 inputs into three groups of 27 and then three subgroups of nine in each group. The color is constant in each subgroup of nine by compatibility.

We first show that each group of 27 has at least two colors. Suppose a group has only color $c$. In the graph obtained by restricting to the group, the load at level two in direction $r$ is at most three. Its first two output digits cannot both be fixed, by the half-capacity bound at width 27 and height exponent nine.

At level one of $w$ the charge from the other two groups is constant throughout the chosen group in each direction and is a multiple of nine. If this charge reaches 18 in one direction, the restricted graph has load at most three at level one in that direction. Its first digit is fixed. By the [half-capacity dichotomy](../../proofs/Factors/TorusFivePeakGap.lean) this load must vanish throughout. That permits two quiet divisions, forcing its first two digits to be fixed, a contradiction. See [Slice.noThin](../../proofs/Geometry/TorusFiveArborSixthSlice.lean). Each direction therefore receives at most nine outside points. At least $54-18=36$ points of the other groups also have color $c$.

Now use only points of color $c$. Subtract $r$ times the group index from the next digit of $w$. The three possible residues are the three [parallel lines](../../proofs/Geometry/TorusFiveArborSixthMark.lean) of direction $r$. Two points in different groups on the same line contribute to each other's level-two loads in that direction.

* A line has at most 26 points from any one group. All 27 would force the restricted graph to have its first two digits fixed.
* A point has at most nine partners in the other groups on its line. Consequently the two other groups together put at most 26 points on any one line. If they both use it, each can place at most nine there.
* If the chosen group occupies all three lines, the others place at most $3\cdot9=27$ points of color $c$ altogether. If it occupies two lines, one has more than nine points of the chosen group, so the others have no points there. They can place at most $9+26=35$ on the two remaining lines.

This [upper bound of 35](../../proofs/Geometry/TorusFiveArborSixthArea.lean) contradicts the required 36. Thus [all three groups vary](../../proofs/Geometry/TorusFiveArborSixthAll.lean).

### Comparing the two cells

In the two cells use a common origin for the sixth digit. Subtract $r$ times the cell index from this digit. Call the result the label. Equal labels in different cells count towards the level-four load in direction $r$ in $Z$. Since this load is at most 27, any label used in both cells occurs on at most three subgroups of nine in either one.

Each group of 27 has a repeated label. The three repeated labels in one cell cannot all differ by [the affine-line argument](../../proofs/Geometry/TorusFiveArborThreeRows.lean). Thus some label occurs in at least four of the nine subgroups in that cell and is [absent from its partner cell](../../proofs/Geometry/TorusFiveArborSixthHeavy.lean). Both cells vary, so each uses exactly two labels. The shared label occurs at most three times in each and at least once per group. It follows that the other label occurs [twice per group](../../proofs/Geometry/TorusFiveArborSixthMajority.lean), covering 54 inputs.

Take this label occurring six times in the first cell. There is a point in the second cell with the same actual sixth digit. Indeed, the second cell uses both labels other than this one, and the change in cell index shifts the label by a nonzero amount at a fixed digit.

### The final count

Each subgroup of nine in the first cell now reduces to the minimum at width nine. The first two quiet divisions follow from variation in each group of 27 and the presence of another varying group. The third follows from the load bound of nine at level two of $w$, which leaves at most one unit after two restrictions in a direction of capacity three. See [the reduction](../../proofs/Geometry/TorusFiveArborSixthCuts.lean).

Every one of the six subgroups sharing the sixth digit with a point of the second cell also shares the seventh digit with that point. A difference would charge a full level-zero direction of a minimum graph at width nine. See [Sheet.matches](../../proofs/Geometry/TorusFiveArborSixthPass.lean).

Choose one of these six subgroups. The same [bound of 108](../../proofs/Geometry/TorusFiveArborSixthBudget.lean) applies in $Z$ at levels five to seven. The two other groups of 27 in the same cell contain four more of the selected subgroups. Their 36 points agree through the seventh digit and each has weight three in $Z$. They use at least 108 units together. The matching point of the second cell uses at least one more. [This contradiction](../../proofs/Geometry/TorusFiveArborSixthClash.lean) proves agreement across rows.

The three patterns are still necessary conditions. Even complete agreement on these five digits does not by itself give a graph or exclude it.

The new modules passed individual Lean checks. They are outside the earlier width-81 replay. The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
