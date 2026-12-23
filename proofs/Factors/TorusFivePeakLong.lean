import TorusFivePeakDepth
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d t k:ℕ}

theorem Feasible.long_lock (ha:0<a) (ho:2<p) (h:Feasible p (a+t+3) n z)
    (b:Prefix p (a+t+3) 2 z) (low:n≤heightIndex p (a+1)+t+4) :
    Prefix p (a+t+3) (t+2) z := by
  induction t generalizing a with
  | zero => exact b
  | succ t ih =>
    have lim := index_grows p (a:=a+1) (by omega)
    have c := ih (a:=a+1) (by omega)
      (by rw [show a+1+t+3=a+t.succ+3 by omega];exact h)
      (by rw [show a+1+t+3=a+t.succ+3 by omega];exact b) (by omega)
    rw [show a+1+t+3=a+t+4 by omega] at c
    by_contra v
    have := h.late (a:=a) (t:=t) ha ho c v
    omega

theorem Feasible.minimal_steps (ha:0<a) (ho:2<p) (h:Feasible p (a+t+3) n z)
    (low:n≤heightIndex p (a+1)+t+2) :
    Prefix p (a+t+3) (t+2) z := by
  have g := index_steps p (a:=a+1) (by omega) (t+1)
  have g' := index_steps p (a:=a+1) (by omega) t
  rw [show a+1+(t+1)=a+t+1+1 by omega] at g
  rw [show a+1+t=a+t+1 by omega] at g'
  have one : Prefix p (a+t+3) 1 z := by
    by_contra v
    have r := h.one_input (a:=a+t+1) (d:=0) (by omega) (fun _ _ _ _ => by simp)
      v (fun _ _ _ _ e => h.lip e)
    omega
  apply h.long_lock (a:=a) (t:=t) ha ho _ (by omega)
  by_contra v
  have s := h.two_inputs (a:=a+t) (d:=0) (by omega) one v (fun _ _ _ _ e => h.lip e)
  omega

#print axioms Feasible.long_lock
#print axioms Feasible.minimal_steps
end Torus.Pencil
