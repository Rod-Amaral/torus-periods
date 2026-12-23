import TorusFiveFallPrefix
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ}

theorem prefix_quiet (lip : Lip p z) (b : Prefix p a (d+1) z) {r:F}
    (absent : ∀ x<p^a, load a (d+1) r z x=0) : Quiet p a z := by
  induction a generalizing z with
  | zero => exact zero_quiet p z
  | succ a ih =>
    apply all_quiet lip b.flat
    intro i
    apply ih (lip.sub i) (Prefix.step lip b absent i)
    intro x hx
    have e := absent _ (put_lt i hx)
    rw [load_step lip] at e
    exact (mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left e)).resolve_left (prime p).ne_zero

theorem Feasible.skip (h : Feasible p a (n+d) z) (b : Prefix p a d z) {r:F}
    (absent : ∀ x<p^a, load a d r z x=0) :
    ∃ w, Feasible p a n w := by
  induction d generalizing z with
  | zero => exact ⟨_,h⟩
  | succ d ih =>
    have q := prefix_quiet h.lip b absent
    have step := h.cut q
    apply ih step
    · intro x hx y hy
      have e := b x hx y hy
      rw [pow_succ',cut_diff h.lip q hx hy] at e
      exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp e
    intro x hx
    rw [←shift_load h.lip q d r hx]
    exact absent _ hx

theorem direction (ha:0<a) (hn:a≤n) (strict:n<heightIndex p a)
    (h : Feasible p a (n+d) z) (b : Prefix p a d z) (r:F) :
    ∃ x<p^a, 0<load a d r z x := by
  by_contra! no
  exact strict.not_ge ((feasible_iff ha hn).mp (h.skip b (r:=r)
    (fun x hx => Nat.eq_zero_of_le_zero (no x hx))))

#print axioms Feasible.skip
#print axioms direction
end Torus.Pencil
