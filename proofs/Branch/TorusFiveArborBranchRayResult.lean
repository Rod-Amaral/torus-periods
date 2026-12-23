import TorusFiveArborBranchRayStar
namespace Torus.Pencil.Arbor.Depth.BranchRay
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

theorem Leaning.cover (G:Leaning k A t f):Cover k A t f:=by
  induction t generalizing f with
  | zero=>exact G
  | succ t ih=>
    refine ⟨fun i=>ih (G.down i),G.full,?_⟩
    intro V
    cases t with
    | zero=>omega
    | succ t=>exact G.star

theorem leaning (H:Feasible 3 (k+t+2) n z) (T:Tint 3 (k+t+2) (t+1) z f)
    (G:∀l:F,Leaning k A t (f ∘ put l)) (V:Binary (k+t+2) f A B) (N:A≠B):
    Gain (k+t+2) (t+2) z f A:=
  covered H T (fun l=>(G l).cover) V N

theorem excludes729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (G:∀l:F,Leaning 0 A 4 (f ∘ put l)) (V:Binary 6 f A B) (N:A≠B):False:=by
  have K:=Canopy.bound729 H (leaning H T G V N)
  have L:=leaning_size G
  norm_num at L
  omega

theorem restrict729_four (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (G:∀l:F,Leaning 1 A 3 (f ∘ put l)) (V:Binary 6 f A B) (N:A≠B):
    groupSize 3 6 f A≤432:=
  Canopy.bound729_5 H (leaning H T G V N)
end Torus.Pencil.Arbor.Depth.BranchRay
