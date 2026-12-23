import TorusFiveArborCaravanThick
namespace Torus.Pencil.Arbor.Depth.Caravan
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

theorem gather_slice (H:Feasible 3 3 n z) (T:Tint 3 3 2 z f)
    (X:x∈box f C₀ h) (J:i≠h) (E:C₀-A=r*(h-i))
    (P:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A) (L:0<matrix (f ∘ put i) 1 o A):
    ∃q∈Chord.rays 1 r,slice f A i o⊆arc z x q (box f A i):=by
  rw [←slice_size] at L
  obtain ⟨y,Y⟩:=card_pos.mp L
  obtain ⟨q,Q,M⟩:=spread T X (slice_sub _ _ _ _ Y) J.symm
    (r:=r) (by linear_combination -E)
  exact ⟨q,Q,fun v V=>mem_filter.mpr ⟨slice_sub _ _ _ _ V,M.follow (close_slice H P Y V q)⟩⟩

theorem two_slices (H:Feasible 3 3 n z) (T:Tint 3 3 2 z f)
    (X:x∈box f C₀ h) (J:i≠h) (E:C₀-A=r*(h-i)) (R:r≠0)
    (P:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A)
    (N:o≠e) (L:3≤matrix (f ∘ put i) 1 o A) (V:0<matrix (f ∘ put i) 1 e A):
    ∃q∈Chord.rays 1 r,∃w∈Chord.rays 1 r,q≠w ∧
      3≤(arc z x q (box f A i)).card ∧ matrix (f ∘ put i) 1 e A≤(arc z x w (box f A i)).card:=by
  obtain ⟨q,Q,Y⟩:=gather_slice H T X J E P (lt_of_lt_of_le (by decide:0<3) L)
  obtain ⟨w,W,U⟩:=gather_slice H T X J E P V
  rw [←slice_size] at L V ⊢
  refine ⟨q,Q,w,W,?_,L.trans (card_le_card Y),card_le_card U⟩
  rintro rfl
  have B:=piece H X J.symm (union_subset (slice_sub f A i o) (slice_sub f A i e))
    ((mem_filter.mp Q).2.trans_ne R) (fun _ B=>(mem_filter.mp (union_subset Y U B)).2)
  rw [card_union_of_disjoint (slice_apart _ _ _ N)] at B
  omega

theorem third {W:Finset ℕ} (K:W.card=3) (Q:q∈W) (Y:y∈W) (J:q≠y):
    ∃w∈W,∀g:ℕ→ℕ,(∑v∈W,g v)=g q+g y+g w:=by
  have V:y∈W.erase q:=mem_erase.mpr ⟨J.symm,Y⟩
  have E:((W.erase q).erase y).card=1:=by rw [card_erase_of_mem V,card_erase_of_mem Q,K]
  obtain ⟨w,A⟩:=card_eq_one.mp E
  have M:w∈(W.erase q).erase y:=A.symm ▸ mem_singleton_self w
  refine ⟨w,mem_of_mem_erase (mem_of_mem_erase M),fun g=>?_⟩
  rw [←add_sum_erase _ _ Q,←add_sum_erase _ _ V,A,sum_singleton,add_assoc]

end Torus.Pencil.Arbor.Depth.Caravan
