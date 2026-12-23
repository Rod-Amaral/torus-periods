# Two forced ternary digits at width 81

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> Research history. The [complete proof at 81](ternary-four.md) supersedes the earlier open cases. The [next two powers](full-proof-status.md) have separate results.

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

**Theorem.** Suppose a compatible graph $(x,3z(x))$ at width $81$ and height $3^9$ has no collinear triple. Then all $z(x)$ are equal modulo nine. In particular all its graph ordinates are equal modulo 27. See [the final theorem](../../proofs/Growth/TorusFiveWingUniform.lean). This is a necessary condition at the lower of the [two possible periods](width-eighty-one.md).

## If there were an exception

Use input digits $x=h+3i+9j+27k$ from low to high. There are nine groups $(h,i)$ of nine points. The [previous theorem](../../proofs/Growth/TorusFiveCodeActive.lean) gave agreement of $z$ modulo nine except possibly in one group. Suppose this exception occurs at $(h,i-1)$. The two ordinary groups at the same $h$ are $(h,i)$ and $(h,i+1)$. By [the shared digit lemma](../../proofs/Growth/TorusFiveNextPair.lean) these 18 points also agree modulo 27, say at $P$.

At level zero each of the two groups uses a nonzero direction on account of the exception. Thus for each fixed $j$, the three points indexed by $k$ must stay together modulo 81. Indeed, separating a triple requires both directions. By the direction bounds, three different output digits across $j$ are impossible. So each group of nine at $P$ either stays together or divides into six and three. See [the block argument](../../proofs/Growth/TorusFiveWingSix.lean) and [the two distributions](../../proofs/Growth/TorusFiveWingOppose.lean).

## Three tests on a group

At $P+27u$ modulo 81, let $a,b,c$ be level-two charges from outside the group in directions $0,1,2$ respectively. Let $n$ count the retained points. When whole triples are retained and either all nine were present modulo 27 or one nonzero direction already had positive outside charge at level one, the [four-digit bound](wing.md) implies the following [short tests](../../proofs/Growth/TorusFiveWingToll.lean).

* For $n=9$ we need $b,c\le9$.
* For $n=6$ we need $a\le72$, sharpened to 54 if $b+c>0$ and to 27 if both are positive.
* For $n=3$ we need $a\le54$ if $b+c>0$.

At every occupied digit we also have $b,c\le27$. For the two ordinary groups write $A(u),B(u)$ for their counts. Write $x,y$ for the level-two nonzero charges from the 54 points outside $h$. Then the first group's charges are
$$
 54-x-y+3B(u),\qquad x+3B(u+1),\qquad y+3B(u-1).
$$
For the other group exchange $A,B$ and reverse both shifts. The [finite check](../../proofs/Growth/TorusFiveWingOppose.lean) fixes the majority digit in $A$ by translation and allows all integer $0\le x,y\le27$. It forces $x,y\le9$ and a common digit containing all nine points of each group. [The application](../../proofs/Growth/TorusFiveWingTwins.lean) does not impose any conditions on later digits.

## What happens outside the exceptional branch

In each other first branch $g=h\pm1$, each of the two residues different from $P$ modulo 27 but equal modulo nine occurs at most nine times, since it contributes to $x$ or $y$. For a fixed second input digit there are nine points. Modulo 27 they stay together or divide into six and three. The exception takes nine units from the same nonzero level-one direction throughout this branch. Checking the three rows together now gives only two possibilities by [the panel calculation](../../proofs/Growth/TorusFiveWingPanel.lean).

1. All three rows have nine points at $P$.
2. All three rows have six at $P$. In this case **both** nonzero directions already have positive outside charge at level one in every row at $P$.

In the second case each of the two triples at $P$ in a row stays together at the next digit. Moreover the two triples must take the same digit, since separating them would require a fully available direction. Thus each row has a single digit for its six points. Among the three rows some row either agrees with both its neighbors or differs from both.

* Agreement adds 36 to $a$ on top of at least 36 from outside $g$. The six-point test forces $b=c=0$. At least 45 points outside $g$ agree modulo nine, so $a\ge45+36>72$.
* Disagreement adds 36 to $b+c$. Since $b,c\le27$, both are positive. But $a\ge36$ and the six-point test requires $a\le27$.

This [eliminates the second case](../../proofs/Growth/TorusFiveWingNoSix.lean). All 54 points outside $h$ must agree with $P$ modulo 27. The two ordinary groups in $h$ therefore each have deferred charge $54+3\cdot9=81$. They now meet the hypotheses of [the incompatible allocation theorem](../../proofs/Growth/TorusFiveWingCrash.lean). [The resulting contradiction](../../proofs/Growth/TorusFiveWingAnomaly.lean) finishes the proof. [Reduction of the output modulo $3^8$](../../proofs/Growth/TorusFiveWingHue.lean) preserves every digit used here.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
