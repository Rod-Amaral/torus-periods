import TorusFiveArborReserveMajor
import TorusFiveArborBranchRayResult
namespace Torus.Pencil.Arbor.Depth.Reserve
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
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}
open Torus.Pencil.Arbor.Depth.Lens

theorem woven729_four (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Woven 1 A B 4 f) (N:A≠B):False:=by
  have :=woven (k:=0) (t:=4) (c:=2) H T S N
  norm_num at this

theorem woven729_three (H:Feasible 3 6 14 z) (T:Tint 3 6 3 z f)
    (S:Woven 2 A B 3 f) (N:A≠B):False:=by
  have :=woven (k:=1) (t:=3) (c:=2) H T S N
  norm_num at this

theorem leaning729_four (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (G:∀l:F,Leaning 1 A 3 (f ∘ put l)) (V:Binary 6 f A B) (N:A≠B):False:=by
  have K:=scale729_4 H T (BranchRay.leaning H T G V N)
  have L:=leaning_size G
  norm_num at L
  omega

theorem leaning729_three (H:Feasible 3 6 14 z) (T:Tint 3 6 3 z f)
    (G:∀l:F,Leaning 2 A 2 (f ∘ put l)) (V:Binary 6 f A B) (N:A≠B):False:=by
  have K:=scale729_3 H T (BranchRay.leaning H T G V N)
  have L:=leaning_size G
  norm_num at L
  omega
end Torus.Pencil.Arbor.Depth.Reserve
