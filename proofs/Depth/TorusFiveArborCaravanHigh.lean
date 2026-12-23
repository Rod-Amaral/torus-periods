import TorusFiveArborBranchRayThicketHigh
import TorusFiveArborCaravanExclude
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

theorem slice_down (Q:ConstantClass (m+1) (t+1) f):∃i:F,ConstantClass m t (f ∘ put i):=by
  obtain ⟨x,X,P⟩:=Q
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  refine ⟨i,u,U,fun y Y L=>P _ (put_lt i Y) ?_⟩
  rw [dx,pow_succ']
  exact mul_dvd_mul_left _ L

theorem clear729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (W:Mixed9 f)
    (Q:∀i l h A:F,groupSize 3 3 (((f ∘ put i) ∘ put l) ∘ put h) A≤13):¬ConstantClass 6 5 f:=by
  intro K
  obtain ⟨i,K⟩:=slice_down K
  obtain ⟨l,K⟩:=slice_down K
  obtain ⟨h,K⟩:=slice_down K
  obtain ⟨u,K⟩:=slice_down K
  obtain ⟨o,x,_,K⟩:=slice_down K
  have P:=wide729 H T W Q
  apply exclude (layer729 H T W i l h) (W i l h) (Q i l h) (restrict729 H T P W i l h) u
  let g:=((((f ∘ put i) ∘ put l) ∘ put h) ∘ put u) ∘ put o
  have S:Solid 3 1 g (g x):=fun y Y=>K y Y (by simp)
  exact ⟨g x,o,(full_size S).ge⟩

theorem high729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (W:Mixed9 f):
    ∃i l h A:F,14≤groupSize 3 3 (((f ∘ put i) ∘ put l) ∘ put h) A:=by
  by_contra! R
  obtain ⟨i,l,h,A,L⟩:=Thicket.high729 H T
    (clear729 H T W (fun _ _ _ _=>Nat.le_of_lt_succ (R _ _ _ _)))
  exact (R i l h A).not_ge L

end Torus.Pencil.Arbor.Depth.Caravan
