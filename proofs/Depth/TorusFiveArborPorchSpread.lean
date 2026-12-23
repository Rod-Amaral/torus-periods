import TorusFiveArborPorchBeam
namespace Torus.Pencil.Arbor.Depth.Porch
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
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

variable {E:F→ℕ}
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Jetty
variable {N₀ T₀ K₀ B₀:ℕ}
open Torus.Pencil.Arbor.Depth.Spire
open Torus.Pencil.Arbor.Depth.Chord
variable {U₁ U₂ U₃ : Finset ℕ} {a₀ b₀ p₀:F}
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 32000000
open Torus.Pencil.Arbor.Depth.Caravan
variable {b₁' b₂' t₁ t₂ : F}

theorem obstruction (G:Layer 2 4 6 z f) (I:i≠l) (J:i≠h) (K:l≠h)
    (R:r≠0) (D:B-A=r*(l-i)) (E:C₀-A=r*(h-i))
    (W:U₁⊆box f A i) (L:U₁.card=3)
    (M:∀x∈U₁,∀y∈U₁,∀q:ℕ,Chord.Near 2 2 q z x y)
    (V:∀o:F,∃y:ℕ,y<3^2 ∧ (y:F)=o ∧ f (put l y)=B)
    (Y:0<matrix f 2 h C₀) (Z:7≤matrix f 2 i A+matrix f 2 h C₀):False:=by
  obtain ⟨x,X⟩:=card_pos.mp (by omega:0<U₁.card)
  have P:=three_rays G (W X) I R D (by rwa [line_sum I J K D E]) V
  have Q:0<(shadows z x r (box f C₀ h)).card:=by
    unfold matrix groupSize at Y
    obtain ⟨y,Y₁⟩:=card_pos.mp Y
    obtain ⟨Y₁,C⟩:=mem_filter.mp Y₁
    have B₁:=Caravan.enter (i:=h) (mem_range.mp Y₁) C
    obtain ⟨q,U,T⟩:=Caravan.spread G.tint (W X) B₁ J E
    exact card_pos.mpr ⟨q,mem_filter.mpr ⟨U,⟨_,mem_filter.mpr ⟨B₁,T⟩⟩⟩⟩
  have H:=G.good
  have F₁:Disjoint (shadows z x r (box f B l)) (shadows z x r (box f C₀ h)):=by
    apply disjoint_left.mpr
    intro q U F₁
    obtain ⟨N,y,Y₁⟩:=mem_filter.mp U
    obtain ⟨_,w,Z⟩:=mem_filter.mp F₁
    obtain ⟨Y₁,Y₂⟩:=mem_filter.mp Y₁
    obtain ⟨Z,Z₁⟩:=mem_filter.mp Z
    have B₁:=Caravan.join_bound (B:=A) (C₀:=C₀) H Y₁ I.symm K J ((mem_filter.mp N).2.trans_ne R)
    have E₁:U₁⊆arc z y q (box f A i):=fun t V=>mem_filter.mpr ⟨W V,Y₂.flip.follow (M x X t V q)⟩
    have B₂:0<(arc z y q (box f C₀ h)).card:=card_pos.mpr
      ⟨w,mem_filter.mpr ⟨Z,Y₂.flip.follow Z₁⟩⟩
    have :=card_le_card E₁
    omega
  have U:=(card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)) :
    (shadows z x r (box f B l) ∪ shadows z x r (box f C₀ h)).card≤(Chord.rays 1 r).card)
  rw [card_union_of_disjoint F₁,Chord.rays_card] at U
  omega


end Torus.Pencil.Arbor.Depth.Porch
