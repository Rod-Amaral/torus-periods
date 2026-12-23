import TorusFiveArborBranchRayRouteInk
namespace Torus.Pencil.Arbor.Depth.BranchRay.Route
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


theorem price_side (T:Tint 3 (m+1) d z g) (X:x<3^m) (C:g (put i x)=A) (N:h≠i)
    (Q:U₀-tint 3 (d+1) z (put i x)=r*(h-i)):
    table m (d+1) z g A h U₀≤mass 3 m (d+1) z i x r h:=by
  unfold table matrix groupSize
  rw [mass,←card_filter]
  apply card_le_card
  intro w W
  obtain ⟨Y,B₁⟩:=mem_filter.mp W
  obtain ⟨L,J⟩:=mark_iff.mp B₁
  refine mem_filter.mpr ⟨Y,N,?_⟩
  apply tint_match (d:=d+1) (j:=0) (by rw [zero_add];exact ((T.diff (put_lt i X) (put_lt (a:=m) h (mem_range.mp Y))).mp (C.trans L.symm)))
    (by rw [pow_zero,one_mul])
  simpa only [zero_add,J,Int.cast_sub,Int.cast_natCast,put_cast] using Q

theorem price (H:Lip 3 z) (T:Tint 3 (m+1) d z g) (r:F) (P:0<table m (d+1) z g A i U₀):
    ∃x<3^(m+1),g x=A ∧ Matrix.rays (table m (d+1) z g A) i U₀ r≤load (m+1) (d+1) r z x:=by
  unfold table matrix groupSize at P
  obtain ⟨y,Y⟩:=card_pos.mp P
  obtain ⟨X,E⟩:=mem_filter.mp Y
  obtain ⟨C,V⟩:=mark_iff.mp E
  have D:=mem_range.mp X
  have L:=price_side (i:=i) T D C (h:=i+1) (by simp) (r:=r) (U₀:=U₀+r) (by rw [V];ring)
  have L':=price_side (i:=i) T D C (h:=i-1) (by simp) (r:=r) (U₀:=U₀-r) (by rw [V];ring)
  have J:i+1≠i-1:=(show ∀i:F,i+1≠i-1 by decide) i
  have K:=Nat.add_le_add L L'
  rw [←sum_pair J] at K
  refine ⟨_,put_lt i D,C,?_⟩
  rw [load_step H]
  exact K.trans ((sum_le_sum_of_subset (subset_univ _)).trans (Nat.le_add_right _ _))

theorem mark_pair (H:Lip 3 z) (P:PartialPrefix 3 1 3 (child z i) (g ∘ put i) A)
    (Q:matrix g 1 i A=2):
    ∃u:F,table 1 3 z g A i u=2:=by
  have K:0<(Matrix.setOf g A i).card:=by rw [Matrix.size,Q];decide
  obtain ⟨y,Y⟩:=card_pos.mp K
  refine ⟨tint 3 3 z y,?_⟩
  let W:=(range (3^1)).filter fun x=>g (put i x)=A
  let V:=(range (3^1)).filter fun x=>ink 3 z g A (tint 3 3 z y) (put i x)=1
  have E:V=W:=by
    apply filter_congr
    intro x X
    rw [mark_iff]
    exact and_iff_left_of_imp fun C=>Peak.tone H P Y (mem_image.mpr ⟨x,mem_filter.mpr ⟨X,C⟩,rfl⟩)
  exact (congrArg Finset.card E).trans Q

end Torus.Pencil.Arbor.Depth.BranchRay.Route
