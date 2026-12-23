import TorusFiveArborBranchRayPeak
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
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}

theorem Grid.lower_ceiling (G:Grid 5 14 z f A B)
    (K:Ceiling f A (q+1)) (J:Ceiling f B (q+1)) (Q:13≤q):Ceiling f A q:=by
  intro i l h
  have H:=K i l h
  by_contra! L
  exact G.no_peak K J (by omega) (show count27 f A i l h=q+1 by omega)

theorem Grid.reject (G:Grid 5 14 z f A B):False:=by
  suffices U:∀q:ℕ,13≤q → Ceiling f A q → Ceiling f B q → False from
    U 18 (by decide) G.initial G.swap.initial
  intro q Q
  induction q,Q using Nat.le_induction with
  | base=>
    intro K J
    have :=K 0 0 0
    have :=J 0 0 0
    have :=G.balance27 0 0 0
    omega
  | succ q Q ih=>
    intro K J
    exact ih (G.lower_ceiling K J Q) (G.swap.lower_ceiling J K Q)

theorem mixed729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B) (M:Mixed A 5 f):False:=
  (grid H T V N M).reject
end Torus.Pencil.Arbor.Depth.BranchRay
