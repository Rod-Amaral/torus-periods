import TorusFiveArborCaravanRoute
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
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 32000000

theorem use_five (G:Layer 2 (b+1) D z f) (W:Orchard.Mixed 2 f)
    (S:3≤matrix (f ∘ put i) 1 o A) (E:busy (matrix f 2) i A) (Y:matrix f 2 i A=5)
    (Z:twin (matrix (f ∘ put i) 1) A o 2)
    (X:∃B l:F,matrix f 2 i B=4 ∧ 3≤matrix (f ∘ put i) 1 l B):
    fives (matrix f 2) i A:=by
  obtain ⟨B,l,B₁,B₂⟩:=X
  refine ⟨?_,B,B₁,no_cross G W B₂⟩
  intro u v L V X₁ X₂
  obtain ⟨I,J,K,r,R,U,Q⟩:=route i A L V
  have P:=(G.join_three W (show Solid 3 1 ((f ∘ put i) ∘ put o) A from enough S) E).1
  obtain ⟨e,N,M⟩:=Z
  obtain ⟨w,W₁⟩:=force G.good G.tint I J K R U Q X₁ P N S
    (by omega) (by decide:0<3) le_rfl (by omega) (by omega)
  have D₁:=(get_nine G W (i+u)).2.1
  rw [sum_nine] at D₁
  exact D₁ _ w X₂ W₁

theorem use_six (G:Layer 2 (b+1) D z f) (W:Orchard.Mixed 2 f)
    (S:3≤matrix (f ∘ put i) 1 o A) (E:busy (matrix f 2) i A) (Y:matrix f 2 i A=6)
    (Z:twin (matrix (f ∘ put i) 1) A o 3)
    (X:∀u:F,Restriction f u):sixes (matrix f 2) i A:=by
  intro u v L V X₁ X₂ X₃ A₁ Y₁ Y₂
  obtain ⟨I,J,K,r,R,U,Q⟩:=route i A L V
  have P:=(G.join_three W (show Solid 3 1 ((f ∘ put i) ∘ put o) A from enough S) E).1
  obtain ⟨e,N,M⟩:=Z
  obtain ⟨w,W₁⟩:=force G.good G.tint I J K R U Q X₁ P N S
    (by omega) (k:=matrix f 2 (i+u) (A+v)) (by omega) X₃ (by omega) (by omega)
  have D₁:=(get_nine G W (i+u)).2.2.1
  rw [sum_nine] at D₁
  obtain ⟨j,L₁⟩:=D₁ _ _ w Y₁ X₂ W₁
  exact X A₁ (i+u) j Y₂ Y₁ (enough L₁)

end Torus.Pencil.Arbor.Depth.Caravan
