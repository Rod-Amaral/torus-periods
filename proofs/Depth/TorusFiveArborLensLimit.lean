import TorusFiveArborLensBinary
namespace Torus.Pencil.Arbor.Depth.Lens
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

theorem woven_gain (H:Feasible 3 (k+t+1) n z) (T:Tint 3 (k+t+1) t z f)
    (S:Woven k A B t f) (N:A≠B):
    Gain (k+t+1) (t+1) z f A:=S.gain N H T (root _ _ _ _ _) (Nat.lt_succ_self t)

theorem woven_limit (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z)
    (J:0<k+c) (T:Tint 3 (k+t+1) t z f)
    (S:Woven k A B t f) (N:A≠B):t≤2*c:=by
  have K:=(S.binary N H T).total N
  by_cases P:3^(k+t+1)≤2*groupSize 3 (k+t+1) f A
  · exact Canopy.majority H J T (woven_gain H T S N) P
  exact Canopy.majority H J T (woven_gain H T S.flip N.symm) (by omega)

theorem no729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Woven 0 A B 5 f) (N:A≠B):False:=by
  have :=woven_limit (k:=0) (t:=5) (c:=2) H (by decide) T S N
  omega
end Torus.Pencil.Arbor.Depth.Lens
