import TorusFiveKraftMark
namespace Torus.Pencil.Coding
open Finset Torus.Tree Torus.Square
variable {p a n A N : ℕ} [Fact p.Prime] {z Z : ℕ → ℤ}

open Classical in
noncomputable def words (p:ℕ) [Fact p.Prime] : ℕ → (ℕ→ℤ) → ℕ
 | 0,z=>if Active (root p z) then 1 else 0
 | d+1,z=>∑ i:ZMod p,words p d (child z i)

theorem weight (z:ℕ→ℤ) (p a:ℕ) [Fact p.Prime]:
    (∑d∈range a,words p d z*p^(a-d))=∑x∈range (p^a),marks p a z x:=by
  induction a generalizing z with
  | zero=>simp [marks]
  | succ a ih=>
    rw [sum_range_succ',sum_digits p a]
    simp only [marks,put_cast,put_div,words,Nat.add_sub_add_right,tsub_zero,sum_mul]
    conv_lhs=>lhs;rw [sum_comm]
    simp_rw [ih]
    simp only [sum_add_distrib,sum_const,card_univ,ZMod.card,card_range,smul_eq_mul]
    ring

theorem kraft (odd:2<p) (h:Feasible p (a+2) (2*(a+2)+1) z) :
    (∑d∈range (a+2),words p d z*p^(a+2-d))=p^(a+2):=by
  rw [weight]
  simp [unique_mark odd h]

theorem path_four (h:Feasible 3 4 9 z) (i j k:ZMod 3):
    let q:=child z i
    let r:=child q j
    let s:=child r k
    (Active (root 3 s) ↔ ¬Active (root 3 q) ∧ ¬Active (root 3 r)) ∧
    (Active (root 3 q) → ¬Active (root 3 r)):=by
  intro q r s
  have E:=unique_mark (a:=2) (by decide:2<3) h (put i (put j (put k 0)))
  rw [marks,ite_eq_right (Trio.Deeper.no_first (a:=0) h),zero_add,
    put_cast i,put_div i,marks,put_cast j,put_div j,marks,put_cast k,put_div k,marks,marks] at E
  unfold s r q
  split_ifs at E <;> first | omega | tauto

#print axioms kraft
#print axioms path_four

end Torus.Pencil.Coding
