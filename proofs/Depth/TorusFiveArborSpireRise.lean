import TorusFiveArborSpireAnchor
namespace Torus.Pencil.Arbor.Depth.Spire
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

theorem step_up (G:Layer m b D z f) (J:m<D) (P:Pressure m D c (child z i) (f ∘ put i) A)
    (L:k≤groupSize 3 m (f ∘ put i) A)
    (V:∀l:F,N₀≤groupSize 3 m (f ∘ put l) A) (Q:0<k) (U:5*3^m<3*c+k):
    k+2*N₀≤groupSize 3 (m+1) f A ∧ Pressure (m+1) D (3*c+2*N₀) z f A:=by
  have E:groupSize 3 m (f ∘ put i) A+2*N₀≤groupSize 3 (m+1) f A:=by
    rw [row_sum (i:=i) m f A zero_ne_one]
    have :=V (i+1)
    have :=V (i-1)
    omega
  refine ⟨by omega,?_⟩
  apply climb G P rfl (Q.trans_le L) (fun _=>Nat.zero_le _) (by omega) (.inl (by omega)) J
  omega

theorem upper (G:Layer m b D z f) (K:m<D) (P:Pressure m D c (child z i) (f ∘ put i) A)
    (V:∀l:F,N₀≤groupSize 3 m (f ∘ put l) A):
    3*c+2*N₀≤5*3^m:=by
  obtain ⟨x,X,C,Y⟩:=P.high
  have J:=G.join
  have U:=G.budget.three (put_lt i X)
  have W:=price_step G.good.lip (agree_digit G.tint A) (i:=i) X C b
  have L:=V (i+1)
  have R:=V (i-1)
  rw [row_sum (i:=i) m f A zero_ne_one] at W
  have Z:=Y.trans (tail_charge (d₁:=1) (b:=b) (d:=m+1) (by omega) K _ _ _)
  omega

end Torus.Pencil.Arbor.Depth.Spire
