import TorusFiveArborBranchRayZebraSide
namespace Torus.Pencil.Arbor.Depth.BranchRay.Zebra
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
open Torus.Pencil.Arbor.Depth.BranchRay.Route


theorem Side.spent (G:Side z g r) (X:x<3^3) (C:g (put i x)=A):
    let M:=matrix g 3
    peak M i r+peak M i (-r)+sumcol M A+3*need 3 2 5 (child z i) x≤135+M i A:=by
  intro M
  have K₁:=G.toll G.sign (put_lt i X) i
  have K₂:=G.toll (neg_ne_zero.mpr G.sign) (put_lt i X) i
  have J:=G.budget.three (put_lt i X)
  rw [flow_parts] at J
  have D:=price_step G.good.lip (agree_digit G.color A) (i:=i) X C 2
  rw [matrix_sum g 3] at D
  change _ ≤135+groupSize 3 3 (g ∘ put i) A
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at J D
  unfold M
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r G.sign with rfl|rfl
  · rw [show -(1:F)=2 by decide] at K₂ ⊢;omega
  rw [show -(2:F)=1 by decide] at K₂ ⊢;omega

theorem col (g:ℕ→F) (i:F) (u:F):sumcol (matrix (g ∘ put i) 2) u=matrix g 3 i u:=
  (matrix_sum _ 2 _).symm

theorem Side.paid (G:Side z g r) (i:F):Paid (matrix g 3) r i:=by
  refine ⟨G.little i,?_,?_⟩
  · intro K L
    have B₁:4≤Low (matrix (g ∘ put i) 2):=by simp only [Low,col];exact K
    have B₂:High (matrix (g ∘ put i) 2)≤12:=by simp only [High,col];exact L
    obtain ⟨u,Q,D⟩:=Zebra.change (G.basin i) B₁ B₂
    rw [col] at Q
    exact ⟨u,Q,lt_of_not_ge (fun W=>D (G.cell (le_of_eq Q.symm) W).aligned)⟩
  intro u K Q
  obtain ⟨y,Y,C,A₁⟩:=(G.cell K Q).bill
  have L:=G.spent (i:=i) (A:=u) Y C
  change matrix g 3 i u+(if matrix g 3 i u=12 then 11 else 13)≤_ at A₁
  by_cases N:matrix g 3 i u=12
  · rw [ite_eq_left N] at A₁ ⊢;omega
  rw [ite_eq_right N] at A₁ ⊢;omega

theorem Side.form (G:Side z g r):Form (matrix g 3) r:=by
  apply result (fun i=>col_sum (g ∘ put i) 3) G.flat G.sign _ G.paid
  intro i
  have H:=G.basin i
  have K:=minimum H
  have P:=(H.profile (mixed H)).1
  simp only [High,Low,col] at K P
  exact ⟨K.1,K.2,P⟩

theorem Side.total (G:Side z g r) (u:F):groupSize 3 4 g u=27:=
  (matrix_sum _ 3 _).trans (G.form.2 u)

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
