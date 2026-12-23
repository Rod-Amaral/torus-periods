import TorusFiveArborBranchRayTileSlot
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tile
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}

theorem part_index (Z:u∈part g h k₀ g₀):(u:F)=h:=by
  obtain ⟨_,_,a,_,rfl⟩:=part_info Z
  exact put_cast _ _

theorem part_disjoint (g:ℕ→F) (N:h₀≠h₁) (k₀ k₁ g₀ g₁:F):
    Disjoint (part g h₀ k₀ g₀) (part g h₁ k₁ g₁):=by
  apply disjoint_left.mpr
  intro u U V
  exact N ((part_index U).symm.trans (part_index V))

theorem small (G:Clan z f A B i l x)
    (N:h₀≠h₁) (T:Bound 3 3 3 q 2 (child z i) y)
    (Z:y∈part (Matrix.next z i) h₀ k₀ g₀)
    (W:w<3^3) (J:(w:F)=h₁) (C:Matrix.next z i w=g₁)
    (P:Slot z i q y w h₁ k₁):
    matrix (lowerg z i h₀) 1 k₀ g₀+matrix (lowerg z i h₁) 1 k₁ g₁≤3:=by
  let g:=Matrix.next z i
  have K:part g h₀ k₀ g₀ ∪ part g h₁ k₁ g₁ ⊆ range (3^3):=by
    intro u U
    rcases mem_union.mp U with U|U <;> exact mem_range.mpr (part_info U).1
  unfold lowerg
  rw [←part_count,←part_count,←card_union_of_disjoint (part_disjoint g N _ _ _ _)]
  apply T 0 (by decide) _ K
  intro v V
  refine ⟨by simp,?_⟩
  rcases mem_union.mp V with V|V
  · exact lands G (part_info Z).1 (part_index Z) (part_info Z).2.1 (self_slot Z z i q) V
  exact lands G W J C P V

theorem centered (G:Clan z f A B i l x) (Q:(q:F)≠0)
    (J:(y:F)=(v:F)) (C:(3:ℤ)^5∣child z i v-child z i y)
    (P:Walk z i l x q y) (T:Walk z i l x q' v)
    (F₁:Slot z i q y w h k₁) (F₂:Slot z i q' v w h k₁):
    (3:ℤ)^2∣(v:ℤ)-y:=by
  have E:=same_slope G J C P T
  unfold Slot at F₁ F₂
  have L:=change_slope (j:=0) (s:=2) (by simp) F₁ E
  have M:Int.ModEq 243 (child z i w-child z i v) (child z i w-child z i y):=by
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_left]
    exact C
  have D:=Int.modEq_iff_dvd.mp ((Int.ModEq.symm F₂).trans (M.trans L))
  rw [←mul_sub,sub_sub_sub_cancel_left,show 2+3=3+2 by decide,pow_add,mul_assoc] at D
  have K:¬(↑(3:ℕ):ℤ)∣(q':ℤ):=by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd (q':ℤ) 3,Int.cast_natCast]
    have I:((q:ℤ):F)=((q':ℤ):F):=(ZMod.intCast_eq_intCast_iff _ _ 3).mpr
      (Int.modEq_iff_dvd.mpr (by rw [pow_succ'] at E;exact (dvd_mul_right _ _).trans E))
    simp only [Int.cast_natCast] at I
    exact I ▸ Q
  exact (Nat.prime_iff_prime_int.mp (prime 3)).pow_dvd_of_dvd_mul_left 2 K
    ((mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)^3≠0)).mp D)
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
