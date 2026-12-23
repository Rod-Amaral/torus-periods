import TorusFiveArborShoalAgree
namespace Torus.Pencil.Arbor.Depth.Shoal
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
open Torus.Pencil.Arbor.Depth.Pillar

theorem gather_limited (H:Lip 3 z) (P:PartialPrefix 3 (m+1) d z f A)
    (Q:PartialPrefix 3 m d (child z i) (f ∘ put i) A) (X:x<3^m) (C:f (put i x)=A)
    (K:groupSize 3 m (f ∘ put i) A=k)
    (U:∀l:F,j≤groupSize 3 m (f ∘ put l) A)
    (Z:∀r:F,r≠0 → ∀y<3^(m+1),f y=A → load (m+1) d r z y≤q)
    (V:c≤need m b (d+1) (child z i) x) (Y:need (m+1) (b+1) d z (put i x)≤3*c+R)
    (D₁:R<2*k) (D₂:R+q<2*(k+j)):
    PartialPrefix 3 (m+1) (d+1) z f A:=by
  let B:=tint 3 d z (put i x)
  have W:Slack m k j q R f (tint 3 d z) A i B:=by
    refine ⟨(pocket_size f A i).trans K,fun _ J=>shade H P Q X C J,D₁,D₂,?_,?_,?_⟩
    · intro l
      rw [pocket_size]
      exact U l
    · intro r L y M D
      exact (compare P M D r).trans (Z r L y M D)
    intro r L y M D w W E
    have T:=tolls P X C L M D W E b
    have O:=matched H P X C b
    dsimp only at O
    unfold B
    omega
  intro u U₁ A₁ v V₁ C₁
  exact equal_tint (P _ U₁ A₁ _ V₁ C₁) ((W.agree V₁ C₁).trans (W.agree U₁ A₁).symm)

end Torus.Pencil.Arbor.Depth.Shoal
