import TorusFiveArborReachBudget
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

def oneWay (z:ℕ→ℤ) (i l:T) (x y d:ℕ):ℕ:=
  ∑ w∈Allowed 3 4,if l≠i ∧ matchAt 3 (w.1+d) 0 w.2 ((put l y:ℤ)-put i x)
    (z (put l y)-z (put i x)) then 1 else 0

theorem oneWay_pos (N:l≠i) (E:z (put i x)≡z (put l y) [ZMOD (3:ℤ)^d]):
    1≤oneWay z i l x y d:=by
  obtain ⟨m,M⟩:=Int.modEq_iff_dvd.mp E
  have P:Exact 3 0 ((put l y:ℤ)-put i x):=by
    rw [Exact,pow_zero,pow_one]
    refine ⟨one_dvd _,?_⟩
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff _ _ 3]
    simp only [Int.cast_natCast,put_cast]
    exact N.symm
  obtain ⟨⟨a,r⟩,A,L⟩:=some_class P (show (3:ℤ)^0∣m by simp) 3
  have F:matchAt 3 (a+d) 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)):=by
    change matchAt 3 a 0 r _ m at L
    rw [matchAt,M,show 0+1+(a+d)=d+(0+1+a) by omega,pow_add,add_comm a d,
      pow_add _ d a,mul_assoc _ _ (r.val:ℤ),mul_assoc]
    exact Int.ModEq.mul_left' L
  unfold oneWay
  apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) A)
  exact (ite_eq_left ⟨N,F⟩).ge

theorem oneWay_sum (z:ℕ→ℤ) (i l:T) (n d x:ℕ):
    (∑y∈range (3^n),oneWay z i l x y d)≤late n d z i x:=by
  unfold oneWay late cross
  rw [sum_comm]
  apply sum_le_sum
  intro w _
  apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ l))
  exact le_rfl

theorem lateRow (N:l≠i) (P:∀y<3^3,z (put i x)≡z (put l y) [ZMOD (3:ℤ)^d]):
    27≤late 3 d z i x:=by
  apply le_trans _ (oneWay_sum z i l 3 d x)
  exact le_trans (show 27≤∑_∈range (3^3),1 by simp)
    (sum_le_sum (fun y hy=>oneWay_pos N (P y (mem_range.mp hy))))

theorem lateCell (N:l≠i) (P:∀y<3^3,z (put i x)≡z (put l (put k y)) [ZMOD (3:ℤ)^d]):
    27≤late 4 d z i x:=by
  apply le_trans _ (oneWay_sum z i l 4 d x)
  rw [sum_digits 3 3]
  apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ k))
  exact le_trans (show 27≤∑_∈range (3^3),1 by simp)
    (sum_le_sum (fun y hy=>oneWay_pos N (P y (mem_range.mp hy))))

#print axioms lateRow
#print axioms lateCell

end Torus.Pencil.Trio.Reach
