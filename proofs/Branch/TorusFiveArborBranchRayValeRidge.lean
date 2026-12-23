import TorusFiveArborBranchRayValeMany
namespace Torus.Pencil.Arbor.Depth.BranchRay.Vale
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
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {C:F}
variable {α₀ β₀ χ₀ : ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Prism


structure Ridge (z:ℕ→ℤ) (g:ℕ→F):Prop where
  good:Feasible 3 5 13 z
  color:Tint 3 5 5 z g
  budget:Flow.Budget 3 4 2 5 5 z
  even:∀u j h:F,matrix g 4 j u=matrix g 4 h u
  edge:∀r:F,r≠0 → ∀x<3^5,load 5 5 r z x<81

theorem ridge (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 5 (f ∘ put i) A) (V:Visible 3 5 f i A):
    Ridge (child z i) (above 5 z i):=by
  have K (r:F) (R:r≠0):∃l B:F,Face 4 13 5 z f A B i l r:=by
    obtain ⟨l,L,x,X,E⟩:=V r R
    exact ⟨l,f (put l x),H,T,S,L,⟨x,X,rfl⟩,R,E⟩
  obtain ⟨_,_,G⟩:=K 1 one_ne_zero
  have W:Flow.Budget 3 5 1 6 5 z:=Flow.root_budget H (b:=1) (D:=6) rfl
  refine ⟨G.good,G.color,W.down H (prefix_tint T) i,?_,?_⟩
  · intro u j h
    apply Vale.flat _ (fun j=>col_sum (above 5 z i ∘ put j) 4)
    intro r R
    obtain ⟨_,_,D⟩:=K r R
    exact D.diagonal
  intro r R x X
  obtain ⟨_,_,D⟩:=K r R
  exact D.edge X

theorem Island.ridge (G:Island 5 f A l) (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (I:i≠l):Ridge (child z i) (above 5 z i):=by
  apply Vale.ridge H T (G.outer i I)
  intro r R
  obtain ⟨x,X,D⟩:=(G.face H T I R).trit
  exact ⟨l,I.symm,_,X,by rw [D];ring⟩

theorem Ridge.bank (G:Ridge z g) (i:F):Bank (child z i) (g ∘ put i):=
  ⟨G.good.restrict i,G.color.down G.good.lip i,G.budget.down G.good (fun x X y Y=>dvd_trans (pow_dvd_pow _ (by decide:4≤5)) (prefix_tint G.color _ X _ Y)) i⟩

theorem Ridge.pos (G:Ridge z g) (i A:F):0<matrix g 4 i A:=(G.bank i).positive A

theorem Ridge.ray (G:Ridge z g) (R:r≠0) (i A:F):
    matrix g 4 i A+Matrix.rays (matrix g 4) i A r=81:=by
  rw [Matrix.rays,G.even (A+r) _ i,G.even (A-r) _ i,←add_assoc]
  exact three_labels (g ∘ put i) 4 A R

theorem Ridge.strict (G:Ridge z g) (R:r≠0) (X:x<3^4) (C:g (put i x)=A):
    3*load 4 5 r (child z i) x<matrix g 4 i A:=by
  have P:=G.edge r R _ (put_lt i X)
  rw [load_step G.good.lip] at P
  have L:Matrix.rays (matrix g 4) i A r ≤ cross 4 5 r z i x:=cross_two G.color X C r
  have :=G.ray R i A
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Vale
