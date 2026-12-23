import TorusFiveArborLindenMirror
namespace Torus.Pencil.Arbor.Depth.Linden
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
open Torus.Pencil.Arbor.Depth.Cypress

theorem Wing.constant (G:Wing z f) (i l:F)
    (J:0<groupSize 3 3 ((f ∘ put i) ∘ put l) A):
    Solid 3 3 ((f ∘ put i) ∘ put l) A:=by
  obtain ⟨x,X,Q⟩:=Wave.present_iff.mpr J
  exact fun y Y=>(G.row i l y Y).trans ((G.row i l x X).symm.trans Q)


theorem Wing.pair (G:Wing z f) (h:F) (J:54≤Matrix.matrix f 4 h A):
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

theorem Wing.extra (_G:Wing z f) (M:Orchard.Mixed 4 f) (h A:F):∃B:F,B≠A ∧ 0<Matrix.matrix f 4 h B:=by
  have K:=M h A
  unfold Solid at K
  push Not at K
  obtain ⟨x,X,C⟩:=K
  exact ⟨_,C,Wave.present_iff.mp ⟨x,X,rfl⟩⟩


theorem Wing.piece (G:Wing z f) (i l A:F):27 ∣ groupSize 3 3 ((f ∘ put i) ∘ put l) A:=by
  by_cases K:0<groupSize 3 3 ((f ∘ put i) ∘ put l) A
  · obtain ⟨x,X,E⟩:=Wave.present_iff.mpr K
    have V:Solid 3 3 ((f ∘ put i) ∘ put l) A:=by
      intro y Y
      exact (G.row i l y Y).trans ((G.row i l x X).symm.trans E)
    rw [full_size V]
    decide
  rw [Nat.eq_zero_of_not_pos K]
  exact dvd_zero _

theorem Wing.portion (G:Wing z f) (i A:F):27 ∣ groupSize 3 4 (f ∘ put i) A:=by
  rw [row_sum (i:=0) 3 _ A zero_ne_one]
  exact dvd_add (G.piece i _ _) (dvd_add (G.piece i _ _) (G.piece i _ _))

theorem Wing.portions (G:Wing z f) (A:F):27 ∣ groupSize 3 5 f A:=by
  rw [row_sum (i:=0) 4 _ A zero_ne_one]
  exact dvd_add (G.portion _ _) (dvd_add (G.portion _ _) (G.portion _ _))


theorem Wing.center (G:Wing z f) (N:A≠B)
    (P:0<Matrix.matrix f 4 (i+1) B) (Q:0<Matrix.matrix f 4 (i-1) B):
    Low (child z i) (f ∘ put i) A 2:=by
  intro x X C r R
  have K:=Peak.limit G.good G.tint R X (i:=i) (A:=A) C
  have T:0<Matrix.rays (Matrix.matrix f 4) i A r:=by
    unfold Matrix.rays
    rcases (show ∀A B r:F,A ≠ B → r ≠ 0 → A+r=B ∨ A-r=B by decide) A B r N R with L|L
    · rw [L];exact add_pos_of_pos_of_nonneg P (Nat.zero_le _)
    rw [L];exact add_pos_of_nonneg_of_pos (Nat.zero_le _) Q
  norm_num only [Nat.reducePow] at K
  omega


end Torus.Pencil.Arbor.Depth.Linden
