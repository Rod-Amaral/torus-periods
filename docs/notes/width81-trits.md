# Excluding a variable lowest trit at width 81

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> Research history. The [complete proof at 81](ternary-four.md) supersedes the earlier open cases. The [next two powers](full-proof-status.md) have separate results.

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

At width $81=3^4$ the least period is either $3^9=19\,683$ or $3^{10}=59\,049$. The [earlier computations](width-eighty-one.md) support the larger number. The new theorem rules out the entire variable-lowest-digit case at the smaller height, using Lean independently of those computations.

Recall that $19\,683$ is the period exactly if there exists a compatible graph $(x,3z(x))$ with no collinear triple at that height. Number the digits of $z$ starting at zero from the units digit.

**Theorem.** In any such graph $z$ is constant modulo three. In fact there are $i,j\in\mathbb F_3$ and an integer $v$ such that
$$
z(l+3t+9u)\equiv v\pmod 9\qquad\text{whenever }(l,t)\ne(i,j).
$$
Here $l,t$ are representatives between zero and two. Thus at least 72 inputs agree on both low trits. See [no_first_trit and first_81](../../proofs/Growth/TorusFiveCodeActive.lean). The second assertion now follows from [the earlier conditional result](ternary-gaps.md). The smaller candidate has yet to be excluded completely.

## A budget on a branch

Use the loads $L_x(d,r)$ and gaps $G_x(d,r)$ defined in [Partially filled directions](partial-directions.md). The unit of capacity is $H=3^{A-1}$ at width $3^A$. The allowed directions at exponent $N$ have levels $0\le d\le N-A-1$ and nonzero slopes $r$. The last level also includes slope zero. The sum of unused capacities at the proposed height is at most $3H$.

Suppose the lowest digit varies. Two of the three input branches have the same low digit, with a different value on the third. The two repeated branches share their three low output digits by [the first change argument](first-change.md). Fix either repeated branch. Remove one input and output digit by restriction and one more output digit by division. The resulting graph $Z$ is feasible at width 27 and exponent seven. Its lowest digit is constant.

Write $E(x)$ for the sum of the four loads at levels zero and one of this new graph. In the original graph one direction at level zero is completely lost on the branch. Contributions from other branches to levels one and two vanish since the repeated branches agree on the first three digits. Loads from inside the branch scale by three. At later levels the gaps survive the restriction and division. Subtracting these charges from the original budget gives
$$
18+G_x(d,r)\le E(x)
$$
for every allowed direction at level two or three of $Z$. See [the seven charges](../../proofs/Growth/TorusFiveCodeBank.lean), [vanishing external counts](../../proofs/Growth/TorusFiveCodeClear.lean) and [the transfer](../../proofs/Growth/TorusFiveCodeBranch.lean). Keeping a different direction in the count will give an additional term below.

## Showing the next trit is constant

Consider the three width-nine children of $Z$. A child with a varying low trit has a repeated pair of input columns and a third column. Look at a repeated column. Any positive external contribution at level one forces the corresponding count in units of three to be **at least three**. Indeed it delays the split of the final triple, causing a full gap later. The displayed budget then forces both directions at level one to be full there. See [low_cross](../../proofs/Growth/TorusFiveCodeCash.lean). The three-column count shows that at most one child can vary. At that child the two other children must use its repeated value, so there is no such external contribution on the repeated pair. See [alone](../../proofs/Growth/TorusFiveCodeAlone.lean).

Here is why even this last exception is impossible. In the varying child label the two repeated columns $i,l$. Each holds three inputs. Its two unit slopes at each input use only one unit of normalized capacity in total on these columns. The preceding inequality becomes
$$
3+G_x(d,r)\le L_x(1,1)+L_x(1,2)\qquad(2\le d\le3)
$$
in the child's units. See [pressure](../../proofs/Growth/TorusFiveCodePressure.lean). Inside each column the first split must occur at the next available digit. A delay would leave a full gap later and only the other column to fill the two directions now. Hence the columns share two low output digits and each splits into a pair and a singleton on digit two. At both members of each pair the gaps at levels two and three vanish. See [the split](../../proofs/Growth/TorusFiveCodeLive.lean) and [the zero gaps](../../proofs/Growth/TorusFiveCodeDouble.lean).

At level two compare the loads of the repeated entries, first modulo three and then with those of the singletons. The [finite check](../../proofs/Growth/TorusFiveCodeSwap.lean) forces the repeated value of one column to be the singleton value of the other. In some nonzero direction the first pair has no external contribution but its singleton has a positive one. For the gap to vanish, the pair must split at the next digit. Yet at level three, including slope zero, both members must see the opposite singleton in the same direction. This forces the two members to agree on that digit. See [the final comparison](../../proofs/Growth/TorusFiveCodeLast.lean) and [the contradiction](../../proofs/Growth/TorusFiveCodeApart.lean).

## A remainder modulo three

Thus all three children have constant low trit. The prefix matching argument applied on both original branches now gives agreement modulo 81. In the budget we can retain one additional unused capacity $9-L_x(2,s)$ for a nonzero direction $(2,s)$ distinct from $(d,r)$. See [Twice.bal](../../proofs/Growth/TorusFiveCodeLevel.lean).

Each width-nine child now has a fixed low trit and all three of its columns vary on the next trit. Each column has a repeated entry and a singleton. First use the budget without the extra term. In each child the total of the first four loads is at least $6+G_x(d,r)$ at every input and later direction. The [finite classification](../../proofs/Growth/TorusFiveCodeTypes.lean) and [gap test](../../proofs/Growth/TorusFiveCodeTight.lean) leave only three color counts in some order, namely **1, 4, 4**. In the five-entry subcase the earlier digit synchronization lemma supplies the extra unit needed for exclusion.

Consequently, in $Z$ each nonzero direction at level two receives either one or four points from each of the other two children. Its external count is 2, 5 or 8. The internal count is a multiple of three. At least one unit of capacity remains unused, and in the child both level-two loads are strictly below three. By integrality the improved budget increases $6+G_x(d,r)$ to $7+G_x(d,r)$. See [the change of scale](../../proofs/Growth/TorusFiveCodeScale.lean).

In the remaining pattern one color has two entries in one column and one in each of the other two. The two entries have zero gap at every later direction by the improved inequality. They cannot separate at the following digit because the preceding directions already have external contributions. A singleton differing from the pair would have more points on the connecting line outside its own column, creating a positive gap at the pair. Thus all four must agree again. At the final level even the zero slope counts, so the discrepancy is unavoidable. See [the comparison](../../proofs/Growth/TorusFiveCodeFork.lean) and [the exclusion](../../proofs/Growth/TorusFiveCodeEnd.lean). This proves the theorem.

[Text license](../../paper/LICENSE.md) · [Code license](../../LICENSE)
