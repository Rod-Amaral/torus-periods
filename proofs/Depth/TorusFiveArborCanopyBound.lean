import TorusFiveArborCanopyPrice
namespace Torus.Pencil.Arbor.Depth.Canopy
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
open Torus.PrimeBudget

theorem cost_bound (H:Feasible 3 (m+1) n z) (J:n=m+1+(b+D+1))
    (G:Gain (m+1) D z f A):
    Torus.PrimeBudget.cost 3 (m+1) (groupSize 3 (m+1) f A-1)≤(2*(b+1)+1)*3^m:=by
  by_cases K:0<groupSize 3 (m+1) f A
  · obtain ⟨x,X,_,W⟩:=pressure H.lip G K b
    exact W.trans (late_limit H J X)
  have Z (m:ℕ):Torus.PrimeBudget.cost 3 m 0=0:=by
    induction m with
    | zero=>rfl
    | succ m ih=>simp [Torus.PrimeBudget.cost,ih]
  rw [Nat.sub_eq_zero_of_le (by omega:groupSize 3 (m+1) f A≤1),Z]
  exact Nat.zero_le _

theorem limit (H:Feasible 3 (m+1) n z) (J:n=m+1+(b+D+1))
    (G:Gain (m+1) D z f A) (K:(2*(b+1)+1)*3^m<Torus.PrimeBudget.cost 3 (m+1) q):
    groupSize 3 (m+1) f A≤q:=by
  by_contra! L
  have E:=cost_bound H J G
  have :=Torus.PrimeBudget.monotone (by decide:0<3) (m+1)
    (show q≤groupSize 3 (m+1) f A-1 by omega)
  omega

theorem bound729_3 (H:Feasible 3 6 14 z) (G:Gain 6 3 z f A):
    groupSize 3 6 f A≤648:=
  limit (b:=4) H rfl G (by decide)

theorem bound729_4 (H:Feasible 3 6 14 z) (G:Gain 6 4 z f A):
    groupSize 3 6 f A≤514:=
  limit (b:=3) H rfl G (by decide)

theorem bound729_5 (H:Feasible 3 6 14 z) (G:Gain 6 5 z f A):
    groupSize 3 6 f A≤432:=
  limit (b:=2) H rfl G (by decide)

theorem bound729 (H:Feasible 3 6 14 z) (G:Gain 6 6 z f A):
    groupSize 3 6 f A≤298:=
  limit (b:=1) H rfl G (by decide)

theorem bound729_7 (H:Feasible 3 6 14 z) (G:Gain 6 7 z f A):
    groupSize 3 6 f A≤216:=
  limit (b:=0) H rfl G (by decide)
end Torus.Pencil.Arbor.Depth.Canopy
