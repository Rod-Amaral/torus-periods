import TorusFiveArborConfluenceTargets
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

theorem tolls (P:PartialPrefix 3 (m+1) d z f A) (X:x<3^m) (C:f (put i x)=A) (R:r≠0)
    (Y:y<3^(m+1)) (D:f y=A) (W:w<3^(m+1)) (U:f w=A) (b:ℕ):
    (track m f (tint 3 d z) A r y).card+(track m f (tint 3 d z) A (-r) w).card+
      need (m+1) b (d+1) z (put i x) ≤need (m+1) (b+1) d z (put i x):=by
  have E:=(compare P Y D r).trans (toll_ge Y (P _ (put_lt i X) C _ Y D) r)
  have L:=(compare P W U (-r)).trans (toll_ge W (P _ (put_lt i X) C _ W U) (-r))
  rw [flow_parts]
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl
  · rw [show -(1:F)=2 by decide] at L ⊢
    omega
  rw [show -(2:F)=1 by decide] at L ⊢
  omega

theorem surcharge (H:Lip 3 z) (P:PartialPrefix 3 (m+1) d z f A)
    (X:x<3^m) (C:f (put i x)=A) (b:ℕ):
    let B:=tint 3 d z (put i x)
    let L:=3*need m b (d+1) (child z i) x
    let M:=need (m+1) b (d+1) z (put i x)
    L≤M ∧ (M≤L → ∀w<3^(m+1),f w=A → tint 3 d z w=B → (w:F)=i):=by
  intro B L M
  let v:=mark d z f A B
  have V:v (put i x)=0:=(marked _ _ _ _ _ _).mpr ⟨C,rfl⟩
  have K:=price_step H (nested P B) (i:=i) X V b
  let W:=(range (3^(m+1))).filter (fun w=>v w=0)
  let U:=pocket m v 0 i
  have J:U⊆W:=by
    intro w Y
    obtain ⟨Z,T,_⟩:=pocket_info Y
    exact mem_filter.mpr ⟨mem_range.mpr Z,T⟩
  have O:W.card+L≤U.card+M:=by unfold U;rw [pocket_size];exact K
  have :=card_le_card J
  refine ⟨by omega,?_⟩
  intro Z w Y D E
  have A₁:U=W:=eq_of_subset_of_card_le J (by omega)
  have N:w∈U:=by
    rw [A₁]
    exact mem_filter.mpr ⟨mem_range.mpr Y,(marked _ _ _ _ _ _).mpr ⟨D,E⟩⟩
  exact (pocket_info N).2.2

end Torus.Pencil.Arbor.Depth.Confluence
