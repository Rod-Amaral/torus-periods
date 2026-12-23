import TorusFiveArborBranchRayZebraRows
namespace Torus.Pencil.Arbor.Depth.BranchRay.Zebra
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
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay.Route


def stamp (z:ℕ→ℤ) (f:ℕ→F) (A i u r:F) (x:ℕ):F:=
  ink 5 z f A (u+r*((x:F)-i)) x

theorem stamp_row (z:ℕ→ℤ) (f:ℕ→F) (A i u r h:F):
    groupSize 3 4 (stamp z f A i u r ∘ put h) 1=
      Route.table 4 5 z f A h (u+r*(h-i)):=by
  simp only [Route.table,matrix,groupSize,Function.comp_apply,stamp,put_cast]

theorem shade (G:Node 4 z f A B) (R:r≠0) (i u:F):
    groupSize 3 5 (stamp z f A i u r) 1≤81:=by
  let S:Finset ℕ:=(range (3^5)).filter fun y=>stamp z f A i u r y=1
  change S.card≤81
  by_cases K:S.Nonempty
  · obtain ⟨x,X⟩:=K
    obtain ⟨X,P⟩:=mem_filter.mp X
    obtain ⟨C,V⟩:=mark_iff.mp P
    have X₁:x<3^5:=mem_range.mp X
    apply G.shield 5 (by decide) (by decide) r R x X₁ C 0 (by decide) S (filter_subset _ _)
    intro y Y
    obtain ⟨Y,Q⟩:=mem_filter.mp Y
    obtain ⟨D,W⟩:=mark_iff.mp Q
    have Y₁:y<3^5:=mem_range.mp Y
    refine ⟨by simp,?_⟩
    apply tint_match (d:=5) (j:=0) ((G.tint.diff X₁ Y₁).mp (C.trans D.symm)) (by rw [pow_zero,one_mul])
    simp only [zero_add,V,W,Int.cast_sub,Int.cast_natCast]
    ring
  rw [not_nonempty_iff_eq_empty.mp K];decide

theorem fence (G:Node 4 z f A B) (R:r≠0) (i u:F):
    let M:=Route.table 4 5 z f A
    M i u+Matrix.rays M i u r≤81:=by
  intro M
  have K:=shade G R i u
  rw [row_sum (i:=i) 4 _ _ zero_ne_one,stamp_row,stamp_row,stamp_row,sub_self,mul_zero,
    add_zero,add_sub_cancel_left,sub_right_comm,sub_self,zero_sub,mul_one,mul_neg_one,
    ←sub_eq_add_neg] at K
  exact K

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
