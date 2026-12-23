import TorusFiveArborBranchRayGroupReject
namespace Torus.Pencil.Arbor.Depth.BranchRay.Groups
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

theorem cap_eight (A:F) (Q:¬ConstantClass (m+2) m f):Cap A 8 m f:=by
  induction m generalizing f with
  | zero=>
    change groupSize 3 2 f A≤8
    by_contra! L
    have H:Solid 3 2 f A:=enough (by norm_num;omega)
    exact Q ⟨0,by decide,fun y Y _=>(H y Y).trans (H 0 (by decide)).symm⟩
  | succ m ih=>
    intro i
    exact ih (fun W=>Q (W.up (i:=i)))

theorem nine729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B):ConstantClass 6 4 f:=by
  by_contra Q
  have G:Band 4 8 z f A B:=⟨node H T V N,by decide,cap_eight A Q,cap_eight B Q⟩
  exact (G.six (by decide)).reject

theorem frozen_nine (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B):
    ∃x:ℕ,x<729 ∧ ∀y:ℕ,y<729→(3:ℤ)^4∣(y:ℤ)-x→(3:ℤ)^6∣z y-z x:=by
  obtain ⟨x,X,W⟩:=nine729 H T V N
  exact ⟨x,X,fun y Y K=>(T.diff X Y).mp (W y Y K).symm⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Groups
