import TorusFiveArborDuetMinor
namespace Torus.Pencil.Arbor.Depth.Trine
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
variable {C I J K L:ZMod 3}
theorem exterior (T:Tint 3 (a+2) d z f)
    (miss:∀l:F,l≠i → groupSize 3 (a+1) (f ∘ put l) A≤q)
    (X:x<3^(a+1)) (U:f (put i x)=A):
    (3-1)*3^(a+1)≤(3-1)*q+∑r∈units 3,cross (a+1) d r z i x:=by
  unfold cross
  rw [sum_comm]
  apply le_trans _ (Nat.add_le_add_left (sum_le_sum_of_subset (erase_subset i (univ:Finset (ZMod 3)))) _)
  have e₁:(3-1)*q=∑_∈univ.erase i,q:=by simp [card_erase_of_mem,ZMod.card]
  rw [e₁,←sum_add_distrib]
  have e:(3-1)*3^(a+1)=∑_∈univ.erase i,3^(a+1):=by simp [card_erase_of_mem,ZMod.card]
  rw [e]
  apply sum_le_sum
  intro l hl
  have li: l≠i:=(mem_erase.mp hl).1
  apply le_trans _ (Nat.add_le_add_right (miss _ li) _)
  unfold groupSize
  rw [card_filter,sum_comm (s:=units 3),←sum_add_distrib]
  calc
    3^(a+1)=∑_∈range (3^(a+1)),1:=by simp
    _ ≤ _:=by
      apply sum_le_sum
      intro y hy
      have Y:=mem_range.mp hy
      by_cases W:f (put l y)=A
      · exact le_add_right (by simp [W])
      apply le_trans _ (Nat.le_add_left _ _)
      let r:F := (f (put l y)-A)/(l-i)
      have nr:r≠0:=div_ne_zero (sub_ne_zero.mpr W) (sub_ne_zero.mpr li)
      apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_units.mpr nr))
      rw [ite_eq_left (show l≠i ∧ matchAt 3 d 0 r ((put l y:ℤ)-put i x)
        (z (put l y)-z (put i x)) from ⟨li,?_⟩)]
      rw [matchAt,show 0+1+d=d+1 by omega,mul_assoc]
      apply (T _ (put_lt i X) _ (put_lt l Y)).trans
      rw [pow_succ]
      apply Int.ModEq.mul_left'
      rw [←ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val,U]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm

end Torus.Pencil.Arbor.Depth.Trine
