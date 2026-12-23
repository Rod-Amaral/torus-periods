import TorusFiveFallCharge
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {b:ℕ}

theorem Feasible.account (h : Feasible p (a+1) n z) (le:b+1≤a+1) (x:ℕ) :
    (b+1)*((p-1)*p^a) ≤ longLoad p (a+1) (b+1) z x +
    ∑ d∈range (b+1), ∑ r∈units p, load (a+1) d r z x := by
  let U := range (p^(a+1))
  let C (d:ℕ) (r:F) (y:ℕ) := wt (a+1) d r ((y:ℤ)-x) (z y-z x)
  have rearr : (∑ y∈U, ∑ d∈range (b+1), ∑ r∈units p, C d r y) =
      ∑ d∈range (b+1), ∑ r∈units p, load (a+1) d r z x := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have sm := sum_le_sum (s:=U) fun y _ => charge h.lip le x y
  rw [sum_add_distrib] at sm
  rw [←rearr]
  apply le_trans _ sm
  rw [sum_comm]
  have e := sum_congr (rfl : range (b+1) = range (b+1))
    (fun j hj => count_exact (p:=p) (lt_of_lt_of_le (mem_range.mp hj) le) x)
  unfold U
  rw [e,sum_const,card_range,smul_eq_mul]

theorem Feasible.long_lower (h : Feasible p (a+1) n z) (le:b+1≤a+1)
    {x:ℕ} (hx:x<p^(a+1)) :
    (p-1)*p^a ≤ useU p (a+1) z x + longLoad p (a+1) (b+1) z x := by
  let f (d:ℕ) := ∑ r∈units p, load (a+1) d r z x
  have lim (d:ℕ) : f d≤(p-1)*p^a := by
    have e : f d ≤ ∑ _r∈units p, p^a :=
      sum_le_sum fun r hr => load_any h.free hx (mem_units.mp hr)
    simpa [units_card] using e
  have le' : (∑ d∈range b, f (d+1)) ≤ b*((p-1)*p^a) := by
    simpa using sum_le_sum (s:=range b) (fun d _ => lim (d+1))
  have g : (b+1)*((p-1)*p^a) ≤ longLoad p (a+1) (b+1) z x + ∑ d∈range (b+1), f d :=
    h.account le x
  rw [sum_range_succ',add_mul,one_mul] at g
  change _ ≤ f 0 + _
  omega

#print axioms Feasible.long_lower
end Torus.Pencil
