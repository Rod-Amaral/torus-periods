import TorusFiveArborOrchardRotate
namespace Torus.Pencil.Arbor.Depth.Orchard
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

theorem Stand.large (G:Stand 2 4 z f) (W:Mixed 2 f)
    (Q:7≤matrix f 2 i A) (E:Peak.Both (matrix f 2) i A):
    ∃x<3^2,f (put i x)=A ∧
      2*matrix f 2 i A+sumcol (matrix f 2) A+18≤need 3 4 3 z (put i x):=by
  obtain ⟨l,L,_⟩:=Canopy.fullest 1 (f ∘ put i) A
  norm_num only [Nat.reducePow,Nat.reduceAdd] at L
  have K:3≤groupSize 3 1 ((f ∘ put i) ∘ put l) A:=by unfold matrix at Q;omega
  obtain ⟨_,x,X,C,Y⟩:=G.burden W K E
  have V:=price_step G.good.lip (agree_digit G.tint A) (i:=i) X C 4
  rw [matrix_sum f 2] at V
  change _ ≤matrix f 2 i A+_ at V
  norm_num only [Nat.reduceAdd] at V
  exact ⟨x,X,C,by omega⟩

theorem Stand.cost (G:Stand 2 4 z f) (W:Mixed 2 f):Cost (matrix f 2):=by
  intro i A K
  refine ⟨Matrix.rays_bound G.good G.tint K one_ne_zero,
    Matrix.rays_bound G.good G.tint K (by decide:(2:F)≠0),?_⟩
  intro U L J
  obtain ⟨x,X,C,Y⟩:=G.large W U ⟨L,J⟩
  have :=G.budget.three (put_lt i X)
  norm_num only [Nat.reducePow,Nat.reduceMul] at this
  omega

theorem Stand.remains (G:Stand 2 4 z f) (W:Mixed 2 f)
    (Q:7≤matrix f 2 i A):Remains (rotate (matrix f 2) i A):=by
  refine apply_table (rotated (G.cost W) i A) (fun _ _=>W.upper _ _) ?_ (by simp [rotate,Q])
  intro h
  have Z:=col_sum (f ∘ put (i+h)) 2
  change matrix f 2 (i+h) 0+matrix f 2 (i+h) 1+matrix f 2 (i+h) 2=9 at Z
  unfold rotate
  rcases Torus.Pencil.Trio.cases3 A with rfl|rfl|rfl
  · simpa using Z
  · rw [show (1:F)+0=1 by decide,show (1:F)+1=2 by decide,show (1:F)+2=0 by decide]
    omega
  rw [show (2:F)+0=2 by decide,show (2:F)+1=0 by decide,show (2:F)+2=1 by decide]
  omega

theorem Stand.no_eight (G:Stand 2 4 z f) (W:Mixed 2 f) (i A:F):matrix f 2 i A≤7:=by
  by_contra! L
  have Y:=(G.remains W (i:=i) (A:=A) (by omega)).1
  simp [rotate] at Y
  omega

end Torus.Pencil.Arbor.Depth.Orchard
