import TorusFiveArborBranchRayRouteCheckRows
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


theorem Crown.toll (G:Crown z g A) (X:x<3^3) (C:g x=A)
    (Q:Reaches (table 2 4 z g A) r 4):4≤Flow.toll 3 3 z x 4 r:=by
  obtain ⟨i,u,P,K⟩:=Q
  obtain ⟨y,Y,E,V⟩:=price G.basin.good.lip G.basin.color r P
  exact K.trans (V.trans (toll_ge Y ((G.basin.color.diff X Y).mp (C.trans E.symm)) r))

theorem Crown.complicated (G:Crown z g A):¬simple (matrix g 2) A:=by
  intro Q
  let M:=table 2 4 z g A
  have K (i:F):Matrix.label (M i)∈leanRows:=by
    unfold M;rw [G.down]
    exact ((G.trace i).2 (G.limited i)).2.1 (G.simple_pairs Q i)
  have V:=finite_simple _ (K 0) _ (K 1) _ (K 2)
  rw [read_matrix (M:=M) G.size_le] at V
  obtain ⟨D,E,i,u,U,W⟩:=V G.limit
  obtain ⟨x,X,C,L⟩:=G.pay U
  have :=G.toll X C D
  have :=G.toll X C E
  have Z:=G.basin.low x X
  rw [flow_parts] at Z
  unfold M at W
  norm_num only [Nat.reduceAdd] at Z
  omega

theorem Crown.cost (G:Crown z g A):Costs (table 2 4 z g A) 18:=by
  let M:=table 2 4 z g A
  by_cases K:∀i:F,Matrix.label (M i)∈types
  · have V:=finite_costs _ (K 0) _ (K 1) _ (K 2)
    rw [read_matrix (M:=M) G.size_le] at V
    exact V G.limit
  push Not at K
  obtain ⟨i,V⟩:=K
  unfold M at V;rw [G.down] at V
  obtain ⟨u,Q⟩:=(((G.trace i).2 (G.limited i)).2.2).resolve_left V
  have W:M i u=5:=by unfold M;rw [G.down,Q]
  have E:5≤sumcol M u:=by
    unfold sumcol
    rcases Torus.Pencil.Trio.cases3 i with rfl|rfl|rfl <;>omega
  change Costs M 18
  exact ⟨i,u,by omega,by omega⟩

theorem Crown.due (G:Crown z g A):∃x<3^3,g x=A ∧ 18≤need 3 2 5 z x:=by
  obtain ⟨i,u,D,K⟩:=G.cost
  obtain ⟨x,X,C,P⟩:=G.pay D
  exact ⟨_,X,C,K.trans P⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Route
