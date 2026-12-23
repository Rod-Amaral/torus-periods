import TorusFiveArborCypressRise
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

theorem neighbors (H:Feasible 3 4 (8+D) z) (S:Silent 3 2 D (child z i))
    (P:PartialPrefix 3 4 D z f A) (V:Solid 3 3 (f ∘ put i) A):
    groupSize 3 3 (f ∘ put (i+1)) A+groupSize 3 3 (f ∘ put (i-1)) A≤24:=by
  rw [show 8+D=7+D+1 by omega] at H
  obtain ⟨x,X,T⟩:=initial (H.restrict i) S
  have E:=Groups.price_step H.lip P (i:=i) X (V x X) 3
  have K:=Reserve.upper H (b:=3) (D:=D) (by omega) (put_lt i X)
  rw [row_sum (i:=i) 3 f A zero_ne_one] at E
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at K E
  omega

theorem apart (H:Feasible 3 4 (8+D) z) (S:Silent 3 2 D (child z i)) (N:l≠i)
    (Q:∀x<3^3,∀y<3^3,(3:ℤ)^D∣z (put l y)-z (put i x)):False:=by
  let f:ℕ→F:=fun u=>if (u:F)=i ∨ (u:F)=l then 0 else 1
  have K:Solid 3 3 (f ∘ put i) 0:=fun _ _=>by simp [f,put_cast]
  have V:Solid 3 3 (f ∘ put l) 0:=fun _ _=>by simp [f,put_cast]
  have U (u:ℕ) (X:u<3^4) (C:f u=0):(3:ℤ)^D∣z u-z (put i 0):=by
    obtain ⟨a,y,Y,rfl⟩:=breakdown X
    have L:a=i ∨ a=l:=by
      by_cases W:a=i
      · exact Or.inl W
      right;simpa [f,put_cast,W] using C
    rcases L with rfl|rfl
    · simpa only [sub_sub_sub_cancel_left] using
        dvd_sub (Q 0 (by decide) 0 (by decide)) (Q y Y 0 (by decide))
    exact Q 0 (by decide) y Y
  have P:PartialPrefix 3 4 D z f 0:=by
    intro x X C y Y L
    simpa only [sub_sub_sub_cancel_right,Nat.cast_ofNat] using dvd_sub (U y Y L) (U x X C)
  have W:=neighbors H S P K
  have T:=full_size V
  norm_num only [Nat.reducePow] at T
  rcases (show ∀i l:F,l≠i → l=i+1 ∨ l=i-1 by decide) i l N with rfl|rfl <;> omega

end Torus.Pencil.Arbor.Depth.Cypress
