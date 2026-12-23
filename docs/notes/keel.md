# A pair of groups of 27 cannot be compressed together

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## The condition at 729

Consider any candidate compatible graph $(x,3z(x))$ for the smaller period $3^{14}$. In every class of 81 inputs modulo 9, choose **any two** of its three subclasses modulo 27. In the union of these two subclasses there must be distinct inputs $x,y$ with
$$
  v_3(z(y)-z(x)) \le v_3(y-x)+3.
$$
Use infinite valuation for a zero difference. No hypothesis about the first varying trit is needed. This is [Keel.exception](../../proofs/Depth/TorusFiveArborKeelGrid.lean) with the two fixed input trits removed from the local indices.

Call a class of 27 strong if every difference in it gains at least four powers of three. If both selected classes are strong, every value in one must differ modulo $3^6$ from every value in the other, by [Keel.separate](../../proofs/Depth/TorusFiveArborKeelOriginal.lean).

## Adding a third class

The [general theorem](../../proofs/Depth/TorusFiveArborKeelOriginal.lean) applies at a jump of the ternary least-period exponents $h_a$. Suppose
$$
  a>0,\quad a<b,\quad h_a\le b,\quad b+2<h_{a+1}.
$$
In a feasible graph on $3^{a+1}$ inputs at exponent $d+b+2$, no two whole classes modulo three can jointly gain $d+1$ powers of three on all their differences.

If the gain held, subtract a fixed output and divide by $3^{d+1}$ on these two classes. This gives a compatible function $f$ there. Set it to zero on the missing class and extend periodically. Take a feasible width-$3^a$ graph $g$ at exponent $b$. Define
$$
 v(x)=\begin{cases}
  3 f(x)&\text{on the two old classes},\\
  1+9g(\lfloor x/3\rfloor)&\text{on the new class}.
 \end{cases}
$$
The graph $(x,3v(x))$ at exponent $b+2$ is compatible. A line through three old points would lift to a forbidden line by multiplying its vertical step by $3^d$. A line through three new points would descend to one for $g$, dividing horizontal differences by 3 and vertical differences by 9. On each side every vertical difference gains at least two digits over the horizontal one. Across the two sides the vertical difference is divisible by 3 exactly once. The [mixed-triple proof](../../proofs/Depth/TorusFiveArborKeelMixed.lean) uses integer lifts of line differences to exclude such a line. This contradicts $h_{a+1}>b+2$.

At 729, restrict two input trits. The resulting graph has width 81 and exponent 12. Take $a=3,b=7,d=3$ and use the established values $h_3=7,h_4=10$. The forbidden graph would have exponent 9.

## Verification

The 10 local modules through [Original](../../proofs/Depth/TorusFiveArborKeelOriginal.lean) passed targeted Lean checks. All 25 named theorems have [standard axiom reports](../../checks/targeted/keel-axioms.txt) from [this check file](../../checks/targeted/TorusFiveArborKeelCheck.lean.txt). These steps reuse compiled dependencies. The width-729 decision is open.
