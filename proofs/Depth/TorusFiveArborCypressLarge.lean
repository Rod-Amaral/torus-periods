import TorusFiveArborCypressFork
namespace Torus.Pencil.Arbor.Depth.Cypress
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
open Torus.Pencil.Arbor.Depth.Fibre
open Torus.Pencil.Arbor.Depth.Wave
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.Pillar
variable {C₀ C₁ : F}

theorem Lane.constant (G:Lane z f) (i l:F)
    (J:0<groupSize 3 3 ((f ∘ put i) ∘ put l) A):
    Solid 3 3 ((f ∘ put i) ∘ put l) A:=by
  obtain ⟨x,X,Q⟩:=Wave.present_iff.mpr J
  exact fun y Y=>(G.row i l y Y).trans ((G.row i l x X).symm.trans Q)

theorem Lane.big (G:Lane z f) (J:108<groupSize 3 5 f A):Twice f A:=by
  by_contra K
  have E (i:F):groupSize 3 4 (f ∘ put i) A≤27:=by
    by_cases Q:0<groupSize 3 4 (f ∘ put i) A
    · obtain ⟨x,X,C⟩:=Wave.present_iff.mpr Q
      obtain ⟨l,u,U,rfl⟩:=breakdown X
      have V:=G.constant i l (A:=A) (Wave.present_iff.mp ⟨u,U,C⟩)
      have O (h:F) (N:h≠l):groupSize 3 3 ((f ∘ put i) ∘ put h) A=0:=by
        apply Nat.eq_zero_of_not_pos
        exact fun T=>K ⟨i,l,h,N,V,G.constant _ _ T⟩
      rw [row_sum (i:=l) 3 _ A zero_ne_one,O (l+1) (by simp),O (l-1) (by simp),full_size V]
      decide
    omega
  rw [row_sum (i:=0) 4 _ A zero_ne_one] at J
  have R:=E 0
  have P:=E (0+1)
  have V:=E (0-1)
  omega

end Torus.Pencil.Arbor.Depth.Cypress
