# Four possible distributions inside a monochrome 27

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Hypotheses

At width 729 and height exponent 14, assume all outputs agree modulo 243 and their next trit $f$ uses two colors. A [previous result](branch-ray-pure.md) forces 27 inputs in a residue class modulo 27 to agree in $f$. If at least one class of 81 inputs modulo 9 agrees in $f$, the next desired conclusion already holds. Otherwise take a monochrome 27, called $P$, of color A. Work in its enclosing 81 with the first two input and output trits removed.

[MatrixClan](../../proofs/Branch/TorusFiveArborBranchRayMatrixClan.lean) specifies the local hypotheses. They include a feasible graph on 81 inputs with height exponent 12, and the strict direction bounds and projection bounds for A supplied by `Groups.Node 3`. Color $f$ sits at position 3, with lower positions constant. The [flow inequality](branch-ray-flow.md) gives the bound of 135 on the sum of peak charges from position 4 on. Write $x=i+3j+9k+27t$, and let $i$ specify $P$. Fix any B point with first input trit $l$ in the 81. Set $r=(A-B)/(i-l)$.

## Conclusion

Let $g,w$ be output trits 4 and 5, respectively. In $P$ write $M_{ju}$ for the number of inputs with second trit $j$ and $g=u$. The theorem `Matrix.Clan.profile` in [MatrixProfile](../../proofs/Branch/TorusFiveArborBranchRayMatrixProfile.lean) leaves exactly the following list of necessary alternatives. No existence of any alternative is claimed.

| Rows of $M$ | Additional condition | Minimum A counts in the other two 27s |
|---|---|---|
| $5,4,0$ | All rows identical up to one common column permutation | 15, 15 |
| $4,4,1$ | All rows identical | 24, 24 |
| $4,4,1$ | Singleton column $u-rj$ for one fixed $u$ | 24, 24 |
| One $4,4,1$ and two $5,4,0$ | Column totals $11,8,8$ in some order | 24, 27 |

The count bounds follow by `Matrix.Clan.neighbor` for the two signs. [MatrixAgree](../../proofs/Branch/TorusFiveArborBranchRayMatrixAgree.lean) and [MatrixJoin](../../proofs/Branch/TorusFiveArborBranchRayMatrixJoin.lean) give the additional restriction that **$w$ is constant at fixed $j,g$**. In particular it is globally constant on the column of size 15 in the first case.

## Where the restrictions come from

1. A B point outside $P$ fills one full direction with the 27 points of $P$. Projecting one digit further forces each diagonal $g-rj=\text{constant}$ to contain exactly nine points. Capacity in the opposite direction limits the other diagonals. The case of constant $g$ was excluded [separately](branch-ray-apex.md).
2. The inherited direction budget for $P$ is 45. For a nine in $P$, the other two nines use at least 18, leaving at most 9 after dividing by three. Any solid trio in $g$ would therefore require its column in that nine to have size at most three. The small table in [MatrixRows](../../proofs/Branch/TorusFiveArborBranchRayMatrixRows.lean) then forces every trio to have a 2-to-1 split and leaves row types $6,3,0$, $6,2,1$, $5,4,0$, and $4,4,1$. Diagonal constraints and local direction bounds force agreement of $w$ in each cell.
3. Suppose all three nines each give six points of a common $g$. The alignment and projection arguments force deeper agreement in these groups. Their charge at levels 5 and above is at least 33 in $P$ by [MatrixPrice](../../proofs/Branch/TorusFiveArborBranchRayMatrixPrice.lean). A minority point of $P$ sees six points in each sign inside $P$, so each sibling has at least 18 A points. Hence the enclosing 81 needs at least $3\cdot33+18+18=135$. This exhausts its entire budget. [MatrixDues](../../proofs/Branch/TorusFiveArborBranchRayMatrixDues.lean) records the inequality with the exact unused capacity as a nonnegative correction.
4. Equality means that for both signs at level 4, every peak load is accounted for by contacts from the chosen point in the group of 18 to outside $P$. Projection bounds each such contact count by nine. But any contact forces a reverse load of at least 18, since all 18 points of the group agree through $g$. Thus both peak loads vanish. As there is an A point outside $P$, this forces $g$ to be constant on $P$, a contradiction. See [MatrixEqual](../../proofs/Branch/TorusFiveArborBranchRayMatrixEqual.lean) and [MatrixExcess](../../proofs/Branch/TorusFiveArborBranchRayMatrixExcess.lean).

All 19 source modules passed targeted incremental Lean checks. The [axiom log](../../checks/targeted/branch-ray-matrix-axioms.txt) covers all 70 named theorems and contains only standard Lean axioms. Dependencies were cached. The remaining distributions are open in this step.
