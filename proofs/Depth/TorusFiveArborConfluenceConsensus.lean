import TorusFiveArborConfluenceCore
namespace Torus.Pencil.Arbor.Depth.Confluence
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
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.Survey
open Torus.Pencil.Arbor.Depth.Screen
open Torus.Pencil.Arbor.Depth.BranchRay.Vale
open Torus.Pencil.Arbor.Depth.BranchRay.Prism
open Zebra (pocket pocket_info pocket_size track)
variable {C₀: F} {j₀ D₀ : ℕ}

theorem Core.agree (G:Core m k j f g A i B) (X:x<3^(m+1)) (C:f x=A):g x=B:=by
  by_contra D
  obtain ⟨N,r,R,V,K⟩:=G.move X C D
  obtain ⟨h,J,H⟩:=Torus.Pencil.Trio.other N
  have E:(x:F)-i=h-(x:F):=(show ∀v i h:F,v≠i → h≠i → h≠v → v-i=h-v by decide) _ _ _ N J H
  let L:=track m f g A r x
  let M:=track m f g A (-r) x
  have Q (w:ℕ) (W:w∈pocket m f A h):w∈L ∨ g w=B ∧ w∈M:=by
    obtain ⟨Y,U,T⟩:=pocket_info W
    by_cases Z:g w=B
    · refine .inr ⟨Z,mem_filter.mpr ⟨mem_range.mpr Y,U,by rw [T];exact H,?_⟩⟩
      rw [Z,T,←E]
      linear_combination -V
    refine .inl (mem_filter.mpr ⟨mem_range.mpr Y,U,by rw [T];exact H,?_⟩)
    linear_combination G.direction X C R K Y U Z - V
  have F₁:Disjoint (pocket m f A i) (pocket m f A h):=by
    rw [disjoint_left]
    intro u U W
    exact J ((pocket_info W).2.2.symm.trans (pocket_info U).2.2)
  have S (V₁:Finset ℕ) (Y:pocket m f A i ∪ pocket m f A h⊆V₁):k+j≤V₁.card:=by
    have :=card_le_card Y
    rw [card_union_of_disjoint F₁,G.center] at this
    exact (Nat.add_le_add_left (G.large h) k).trans this
  have Z:k+j≤L.card+M.card:=by
    apply le_trans _ (card_union_le L M)
    apply S
    intro w W
    rcases mem_union.mp W with Y|Y
    · exact mem_union_left _ (K Y)
    exact mem_union.mpr ((Q _ Y).imp_right And.right)
  have Z₁:=(G.bill _ R _ X C _ X C).2 Z
  apply (G.upper _ R _ X C).not_ge
  apply S
  intro w W
  rcases mem_union.mp W with Y|Y
  · exact K Y
  rcases Q _ Y with T|T
  · exact T
  obtain ⟨P₁,P₂,P₃⟩:=pocket_info Y
  exact (J (P₃.symm.trans (Z₁ w P₁ P₂ T.1))).elim

end Torus.Pencil.Arbor.Depth.Confluence
