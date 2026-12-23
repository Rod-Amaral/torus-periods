import TorusFivePeakInputs
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p

theorem Feasible.lock_three (ha:0<a) (ho:2<p) (h:Feasible p (a+4) n z)
    (one:n<heightIndex p (a+3)+2) (two:n<heightIndex p (a+2)+4)
    (three:n<heightIndex p (a+1)+6) : Prefix p (a+4) 3 z := by
  have b : Prefix p (a+4) 0 z := fun _ _ _ _ => by simp
  have x : Prefix p (a+4) 1 z := by
    by_contra v
    exact one.not_ge (h.one_input (a:=a+2) (by omega) b v (fun _ _ _ _ d => h.lip d))
  have y : Prefix p (a+4) 2 z := by
    by_contra v
    exact two.not_ge (h.two_inputs (a:=a+1) (d:=0) (by omega) x v (fun _ _ _ _ d => h.lip d))
  by_contra v
  exact three.not_ge (h.three_inputs (d:=0) ha ho y v (fun _ _ _ _ d => h.lip d))

theorem Feasible.slow_growth (ha:0<a) (ho:2<p) (h:Feasible p (a+4) n z)
    (slow:n≤heightIndex p (a+1)+3) : Prefix p (a+4) 3 z := by
  have g : heightIndex p (a+1)+1≤heightIndex p (a+2) :=
    index_grows p (a:=a+1) (by omega)
  have g' : heightIndex p (a+2)+1≤heightIndex p (a+3) :=
    index_grows p (a:=a+2) (by omega)
  exact h.lock_three ha ho (by omega) (by omega) (by omega)

#print axioms Feasible.lock_three
#print axioms Feasible.slow_growth
end Torus.Pencil
