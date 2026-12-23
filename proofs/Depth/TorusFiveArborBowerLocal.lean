import TorusFiveArborBowerColor
namespace Torus.Pencil.Arbor.Depth.Bower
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
open Torus.Pencil.Arbor.Depth.Shoal
variable {b₁' b₂' t₁ t₂: F} {u₄:ℤ}
open Torus.Pencil.Arbor.Depth.Shuttle
open Torus.Pencil.Arbor.Depth.BranchRay.Fern

theorem tri81_somewhere (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (i:F):
    ∃l:F,∀A:F,0<matrix (f ∘ put i) 4 l A:=by
  by_contra! R
  have K (l:F):∃A:F,matrix (f ∘ put i) 4 l A=0:=by
    obtain ⟨A,U⟩:=R l
    exact ⟨A,by omega⟩
  have Q:=no_constant H T K
  have H₁:=H.restrict i
  have T₁:=T.down H.lip i
  obtain ⟨L,G⟩:=Fern.island.rows H₁ T₁ Q
  have J:=Quorum.Model.join (fun l=>(G l).model) (G.limits H₁ T₁).rules
  have P (u:F):0<(Quorum.merge L).win u:=by
    by_contra! D
    have Z:=tricolor243 H T i u
    rw [matrix_sum,sumcol] at Z
    obtain ⟨l,X⟩:∃l:F,0<matrix (f ∘ put i) 4 l u:=by
      by_contra! V
      have :=V 0
      have :=V 1
      have :=V 2
      omega
    obtain ⟨C,E⟩:=K l
    have M:=many H T E X
    have F₁:=Quorum.absent_row (Nat.eq_zero_of_le_zero D) l
    have Y:=(G l).model.count u
    have :=(G l).model.scale.room u
    unfold matrix at M
    norm_num only [Nat.reducePow,Nat.reduceAdd] at Y this
    omega
  exact (P 2).ne' (J.scale.few 0 1 2 (by decide) (by decide) (by decide) (P 0) (P 1)).1

end Torus.Pencil.Arbor.Depth.Bower
