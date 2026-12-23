import TorusFiveArborCypressAlways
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

theorem Lane.heavy (G:Lane z f) (h:F):∃A:F,54≤Matrix.matrix f 4 h A:=by
  obtain ⟨A,i,l,N,V,B⟩:=G.always h
  refine ⟨A,?_⟩
  unfold Matrix.matrix
  rw [row_sum (i:=i) 3 _ A (sub_ne_zero.mpr N).symm,add_sub_cancel,full_size V,full_size B]
  omega

theorem Lane.pair (G:Lane z f) (h:F) (J:54≤Matrix.matrix f 4 h A):
    ∃i l:F,l≠i ∧ Solid 3 3 ((f ∘ put h) ∘ put i) A ∧ Solid 3 3 ((f ∘ put h) ∘ put l) A:=by
  by_contra K
  unfold Matrix.matrix at J
  obtain ⟨x,X,C⟩:=Wave.present_iff.mpr (lt_of_lt_of_le (by decide:0<54) J)
  obtain ⟨l,u,U,rfl⟩:=breakdown X
  have V:=G.constant h l (A:=A) (Wave.present_iff.mp ⟨u,U,C⟩)
  have O (i:F) (N:i≠l):groupSize 3 3 ((f ∘ put h) ∘ put i) A=0:=by
    apply Nat.eq_zero_of_not_pos
    exact fun T=>K ⟨l,i,N,V,G.constant _ _ T⟩
  rw [row_sum (i:=l) 3 _ A zero_ne_one,O (l+1) (by simp),O (l-1) (by simp),full_size V] at J
  omega

theorem Lane.extra (G:Lane z f) (h A:F):∃B:F,B≠A ∧ 0<Matrix.matrix f 4 h B:=by
  have K:=G.mixed h A
  unfold Solid at K
  push Not at K
  obtain ⟨x,X,C⟩:=K
  exact ⟨_,C,Wave.present_iff.mp ⟨x,X,rfl⟩⟩

end Torus.Pencil.Arbor.Depth.Cypress
