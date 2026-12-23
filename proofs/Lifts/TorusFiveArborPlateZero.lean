import TorusFiveArborPlateSeven
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}

namespace Plate
open Torus.Tree
variable {i j l x y:ι} {S T U V:Finset ι} {α β γ μ ν ξ:ZMod 3} {f:ι→Point}

open Torus.Compression.SectionLine
variable {d:Option (ZMod 3)} {r:ZMod 3} {L:ℕ}

theorem cost_cases (U:residue F i=residue F j) (G:ι→ℤ):
    cost F G i j=0 ∨ cost F G i j=9 ∨ (cost F G i j=3 ∧ LocalPair F G i j):=by
  by_cases Z:cost F G i j=0
  · exact Or.inl Z
  right
  have K:∃t:Fin (3^2),G j-G i≡(t.val:ℤ)*(F j-F i) [ZMOD (3^2:ℕ)]:=by
    by_contra! R
    apply Z
    simp only [cost,long,spot,Torus.Shear.hits,R,↓reduceIte,sum_const_zero]
  obtain ⟨t,R⟩:=K
  rw [show ((3^2:ℕ):ℤ)=9 by decide] at R
  by_cases A:depth F i=depth F j
  · exact Or.inl (cost_nine A (depth_eq.mpr (R.dvd_iff.mpr (dvd_mul_of_dvd_right (depth_eq.mp A) _))))
  have V:residue G i=residue G j:=residue_eq.mpr ((R.of_dvd (by decide:(3:ℤ)∣9)).dvd_iff.mpr
    (dvd_mul_of_dvd_right (residue_eq.mp U) _))
  exact Or.inr ⟨cost_three U V A,U,V,A⟩

noncomputable def loadInside (E:Finset ι) (f:ι→Point) (i:ι) (d:Option (ZMod 3)):ℕ:=
  ∑j∈(box E f i).erase i,toll f i j d

theorem toll_le (J:j∈(box E f i).erase i) (d:Option (ZMod 3)):
    toll f i j d≤loadInside E f i d:=
  single_le_sum (f:=fun j=>toll f i j d) (fun _ _=>Nat.zero_le _) J

theorem load_div (E:Finset ι) (f:ι→Point) (i:ι) (d:Option (ZMod 3)):
    3∣loadInside E f i d:=by
  apply dvd_sum
  intro j J
  have V:=((level_one d).mp (mem_box.mp (mem_erase.mp J).2).2).1
  unfold toll
  rcases cost_cases V (tag f d) with H|H|⟨H,_⟩ <;>rw [H] <;>decide

theorem Peak.allow (P:Peak E f i) (d:Option (ZMod 3)):
    crossCount E f i d+loadInside E f i d≤9:=budget P.cap P.inside d

theorem Peak.zero (P:Peak E f i) (D:5≤crossCount E f i d):loadInside E f i d=0:=by
  apply sum_eq_zero
  intro j J
  have K:=(mem_erase.mp J).2
  have V:=((level_one d).mp (mem_box.mp K).2).1
  rcases cost_cases V (tag f d) with H|H|⟨_,Q⟩
  · exact H
  · have R:=toll_le J d
    unfold toll at R
    have:=P.allow d
    omega
  · have:=P.low (here P.inside f) K Q
    omega

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan
