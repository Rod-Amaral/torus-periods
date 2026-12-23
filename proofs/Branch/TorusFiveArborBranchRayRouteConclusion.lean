import TorusFiveArborBranchRayRouteCost
namespace Torus.Pencil.Arbor.Depth.BranchRay.Route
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


theorem fail (G:Shelf z g):False:=by
  obtain ⟨A,E⟩:=getHigh (matrix (g ∘ put (0:F)) 2)
  have D:matrix g 3 0 A=18:=
    (matrix_sum _ 2 _).trans (E.symm.trans (heavy G 0))
  have K:Crown (child z (0:F)) (g ∘ put (0:F)) A:=⟨G.basin 0,D,G.below 0 A⟩
  obtain ⟨u,Q⟩:=(K.regular K.complicated).2
  have P:matrix g 3 0 u=3:=Q
  obtain ⟨x,X,C,V⟩:=K.due
  have W:=G.spend (i:=0) (B:=u) (A:=A) (by rw [P];decide) X C
  rw [P,D] at W
  omega

theorem no_solo (G:Peak.Solo z f A B i):False:=fail (Summit.solo G)

structure Twin (z:ℕ→ℤ) (f:ℕ→F) (A B i l:F):Prop extends Enclosed z f A B i where
  ne:l≠i
  mate:Solid 3 4 (f ∘ put l) A

theorem twin (G:Enclosed z f A B i):∃l:F,Twin z f A B i l:=by
  obtain ⟨l,L,S⟩:=G.split.resolve_right no_solo
  exact ⟨l,G,L,S⟩

theorem twin729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B) (Q:¬ConstantClass 6 1 f):
    ∃i j l:F,Twin (child z i) (f ∘ put i) A B j l ∨ Twin (child z i) (f ∘ put i) B A j l:=by
  obtain ⟨i,j,D|D⟩:=Peak.cases729 H T V N Q
  · obtain ⟨l,L⟩:=twin D;exact ⟨i,j,l,Or.inl L⟩
  obtain ⟨l,L⟩:=twin D;exact ⟨i,j,l,Or.inr L⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Route
