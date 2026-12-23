import TorusFivePeakDown
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d t k:ℕ}

theorem Feasible.price_depth (ha:0<a) (ho:2<p) (h:Feasible p (a+t+4) n z)
    (b:Prefix p (a+t+4) (d+t+2) z) (v:¬Prefix p (a+t+4) (d+t+3) z)
    (f:DecidedBy p (a+t+4) (t+3) (d+t+3) z) :
    heightIndex p (a+1)+d+t+6≤n := by
  induction t generalizing n z with
  | zero => exact h.three_inputs ha ho b v f
  | succ t ih =>
    by_cases c:∀ i:F, Prefix p (a+t+4) (d+t+3) (child z i)
    · have r := h.one_input (a:=a+t+3) (d:=d+t+3) (by omega) b v
        (first_if_children h.lip c)
      have s := index_steps p (a:=a+1) (by omega) (t+3)
      rw [show a+1+(t+3)=a+t+3+1 by omega] at s
      omega
    push Not at c
    obtain ⟨i,hi⟩ := c
    by_contra! no
    apply (Nat.not_succ_le_self (heightIndex p (a+1)+d+t+5))
    have big := h.raise_height (b:=(heightIndex p (a+1)+d+t+5)+1) (by omega)
    have e := ih (big.restrict i) (b.down h.lip i) hi (f.down h.lip i)
    omega

theorem Feasible.late (ha:0<a) (ho:2<p) (h:Feasible p (a+t+4) n z)
    (b:Prefix p (a+t+4) (t+2) z) (v:¬Prefix p (a+t+4) (t+3) z) :
    heightIndex p (a+1)+t+6≤n := by
  simpa only [zero_add,add_zero] using h.price_depth (d:=0) ha ho (by simpa using b)
    (by simpa using v) (by simp only [zero_add];exact fun _ _ _ _ e => h.lip e)

#print axioms Feasible.price_depth
#print axioms Feasible.late
end Torus.Pencil
