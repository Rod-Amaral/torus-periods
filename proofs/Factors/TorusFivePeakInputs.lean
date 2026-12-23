import TorusFivePeakThree
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p

def DecidedBy (p a t d:ℕ) (z:ℕ→ℤ) :=
  ∀ x<p^a, ∀ y<p^a, (p:ℤ)^t ∣ (y:ℤ)-x → (p:ℤ)^d ∣ z y-z x

variable {d:ℕ}

theorem Feasible.one_input (ha:0<a) (h:Feasible p (a+2) n z)
    (b:Prefix p (a+2) d z) (v:¬Prefix p (a+2) (d+1) z)
    (f:DecidedBy p (a+2) 1 (d+1) z) :
    heightIndex p (a+1)+d+2≤n := by
  obtain ⟨g,G⟩ := b.tint
  have fixed : First p (a+1) g := by
    intro i x hx
    have pos := Nat.pow_pos (prime p).pos (n:=a+1)
    have s := put_lt i hx
    have t := put_lt i pos
    apply (G.diff s t).mpr
    apply f _ s _ t
    rw [dx,pow_one]
    exact dvd_mul_right _ _
  obtain ⟨_,_,_,x,_⟩ := fixed.both (G.moves v)
  simpa only [add_zero,mul_zero] using x.height (d:=d) ha G h

theorem Feasible.two_inputs (ha:0<a) (h:Feasible p (a+3) n z)
    (b:Prefix p (a+3) (d+1) z) (v:¬Prefix p (a+3) (d+2) z)
    (f:DecidedBy p (a+3) 2 (d+2) z) :
    heightIndex p (a+1)+d+4≤n := by
  obtain ⟨g,G⟩ := b.tint
  apply G.two_price ha h (G.moves v)
  intro i j x hx
  have pos := Nat.pow_pos (prime p).pos (n:=a+1)
  have s := put_lt i (put_lt j hx)
  have t := put_lt i (put_lt j pos)
  apply (G.diff s t).mpr
  apply f _ s _ t
  rw [dx,dx,sq,←mul_assoc]
  exact dvd_mul_right _ _

theorem Feasible.three_inputs (ha:0<a) (ho:2<p) (h:Feasible p (a+4) n z)
    (b:Prefix p (a+4) (d+2) z) (v:¬Prefix p (a+4) (d+3) z)
    (f:DecidedBy p (a+4) 3 (d+3) z) :
    heightIndex p (a+1)+d+6≤n := by
  obtain ⟨g,G⟩ := b.tint
  apply G.three_price ha ho h (G.moves v)
  intro i j k x hx
  have pos := Nat.pow_pos (prime p).pos (n:=a+1)
  have s := put_lt i (put_lt j (put_lt k hx))
  have t := put_lt i (put_lt j (put_lt k pos))
  apply (G.diff s t).mpr
  apply f _ s _ t
  rw [dx,dx,dx,pow_succ,sq,←mul_assoc,←mul_assoc]
  exact dvd_mul_right _ _

#print axioms Feasible.one_input
#print axioms Feasible.two_inputs
#print axioms Feasible.three_inputs
end Torus.Pencil
