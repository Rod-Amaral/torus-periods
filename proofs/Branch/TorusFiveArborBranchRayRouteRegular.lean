import TorusFiveArborBranchRayRouteTrace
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


theorem Crown.trace (G:Crown z g A) (i:F):Trace (paint z g A i):=by
  let M:=paint z g A i
  have P (h:F):M h 0+M h 1+M h 2=2:=G.mass i h
  have Q (h:F):Matrix.label (M h)∈doubles:=by
    have :=P h;have :M h 0≤2:=by omega
    have :M h 1≤2:=by omega
    interval_cases a:M h 0 <;>interval_cases b:M h 1 <;>
      simp only [Matrix.label,doubles,List.mem_cons,List.not_mem_nil,or_false] <;>omega
  have W:=finite_trace _ (Q 0) _ (Q 1) _ (Q 2)
  rw [read_matrix (fun h=>by rw [P];decide)] at W
  refine W ?_ (fun u=>?_) (G.paired i)
  · intro j u D
    have :=G.painted one_ne_zero D
    have :=G.painted (by decide:(2:F)≠0) D
    unfold M at *
    omega
  rw [←show table 2 4 z g A i u=sumcol M u from table_down _ _ 1 3 _ _ _]
  exact G.opened i u

theorem Crown.reg (G:Crown z g A):Route.regular (matrix g 2) A:=by
  by_cases Q:simple (matrix g 2) A
  · intro i
    obtain ⟨⟨j,u,P,Q₁⟩,⟨l,v,W,Q₂⟩⟩:=(G.trace i).1 (G.simple_pairs Q i)
    have :=G.painted one_ne_zero P
    have :=G.painted (by decide:(2:F)≠0) W
    have :=G.per i
    omega
  exact (G.regular Q).1

theorem Crown.limited (G:Crown z g A) (i:F):Limit (paint z g A i) 2:=by
  intro j u D
  have L:=G.painted one_ne_zero D
  have K:=G.painted (by decide:(2:F)≠0) D
  rw [(G.reg i).1] at L
  rw [(G.reg i).2] at K
  omega

theorem Crown.down (_G:Crown z g A) (i:F):table 2 4 z g A i=sumcol (paint z g A i):=
  funext (table_down z g 1 3 i A)

end Torus.Pencil.Arbor.Depth.BranchRay.Route
