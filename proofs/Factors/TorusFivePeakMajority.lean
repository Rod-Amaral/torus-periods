import TorusFivePeakCount
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ} {i:ZMod p}

theorem Feasible.majority (ha:0<a)
    (h:Feasible p (a+2) (n+1) z) (tight:n≤heightIndex p (a+1)+d)
    (all:Prefix p (a+2) d z) (b:Prefix p (a+1) d (child z i)) :
    p^(a+2)+p^(a+1)≤2*(agree p (a+2) (d+1) z (put i 0)).card := by
  have cmp : ∑ r∈units p, 2*cross (a+1) d r z i 0≤∑ _r∈units p,p^(a+1) :=
    sum_le_sum (fun _ hr => h.cross_half ha tight b (mem_units.mp hr))
  rw [←mul_sum,sum_const,units_card,smul_eq_mul] at cmp
  have cost := all.off_count h.lip b
  rw [show a+1+1=a+2 by omega] at cost
  have q : (p-1)*p^(a+1)+p^(a+1)=p^(a+2) := by
    rw [←Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel (prime p).pos,pow_succ' p (a+1)]
  omega

theorem Feasible.most (ha:0<a)
    (h:Feasible p (a+2) (n+1) z) (tight:n≤heightIndex p (a+1)+d)
    (all:Prefix p (a+2) d z) :
    (∀ i:F, ¬Prefix p (a+1) d (child z i)) ∨
    (∃ x<p^(a+2), p^(a+2)<2*(agree p (a+2) (d+1) z x).card) := by
  by_cases v:∀ i:F, ¬Prefix p (a+1) d (child z i)
  · exact Or.inl v
  push Not at v
  obtain ⟨i,hi⟩ := v
  have pos := Nat.pow_pos (prime p).pos (n:=a+1)
  exact Or.inr ⟨_,put_lt i pos,(Nat.lt_add_of_pos_right pos).trans_le (h.majority ha tight all hi)⟩

#print axioms Feasible.majority
#print axioms Feasible.most
end Torus.Pencil
