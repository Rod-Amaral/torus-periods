import TorusFiveTrioFive
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem low_two (hz:Lip 3 z) (flat:¬Active (root 3 z)) (i j l t:T) :
    (3:ℤ)^2 ∣ z (put l t.val)-z (put i j.val) ↔ color z l t=color z i j := by
  have same:root 3 z l=root 3 z i:=Classical.byContradiction fun ne=>flat ⟨l,i,ne⟩
  rw [digit_div hz l,digit_div hz i,same,add_sub_add_left_eq_sub,←mul_sub,
    Nat.cast_ofNat,pow_two,Int.mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0),←Int.modEq_iff_dvd]
  rw [eq_comm,color,color,root,root,ZMod.intCast_eq_intCast_iff]
  rfl

theorem third_match (hz:Lip 3 z) (flat:¬Active (root 3 z)) (r i j l t:T) :
    matchAt 3 2 0 r ((put l t.val:ℤ)-put i j.val) (z (put l t.val)-z (put i j.val)) ↔
      color z l t=color z i j ∧ next z l t=next z i j+r*(l-i) := by
  by_cases e:color z l t=color z i j
  · have same:root 3 z l=root 3 z i:=Classical.byContradiction fun ne=>flat ⟨l,i,ne⟩
    rw [matchAt,digit_div hz l,digit_div hz i,same,add_sub_add_left_eq_sub,
      read_next z l t,read_next z i j,e,←mul_sub,add_sub_add_left_eq_sub,←mul_sub,Nat.cast_ofNat,
      ←mul_assoc (3:ℤ) 3,mul_assoc ((3:ℤ)^2),and_iff_right rfl]
    have m {A B:ℤ}:(9:ℤ)*A≡9*B [ZMOD 27] ↔ A≡B [ZMOD 3] :=
      ⟨fun h=>Int.ModEq.mul_left_cancel' (by decide:(9:ℤ)≠0) h,fun h=>h.mul_left'⟩
    simp only [Nat.reduceAdd,show (3:ℤ)^2=9 by decide,show (3:ℤ)^3=27 by decide,show (3:ℤ)*3=9 by decide]
    rw [m,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,
      ZMod.natCast_zmod_val,next]
    constructor <;> intro c <;> linear_combination c
  constructor
  · intro h
    apply False.elim
    apply e
    apply (low_two hz flat i j l t).mp
    have q:=Int.modEq_iff_dvd.mp h
    have g:=dvd_sub_comm.mp ((pow_dvd_pow (3:ℤ) (by decide:2≤0+1+2)).trans q)
    rw [mul_assoc] at g
    exact (dvd_sub_left (dvd_mul_right _ _)).mp g
  exact fun h=>(e h.1).elim

#print axioms third_match

end Torus.Pencil.Trio
