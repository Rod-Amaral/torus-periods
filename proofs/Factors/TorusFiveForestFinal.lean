import TorusFiveForestBound
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d s t k x y:ℕ} {f:ℕ→ZMod p} {A i l r:ZMod p}

theorem Feasible.uniform_short (odd:2<p) (long:t+3≤n)
    (h:Feasible p n (2*n+1) z) (b:Prefix p n t z) (v:EveryFiber p n t z) : t<p := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le long
  rw [show t+3+a=(a+1)+1+t+1 by omega] at h b v
  obtain ⟨f,w⟩ := b.tint
  exact (v.split (a:=a+1) w h.lip).short odd (by omega) w h

theorem Feasible.fixed_fiber (odd:2<p) (long:t+3≤n) (late:p≤t)
    (h:Feasible p n (2*n+1) z) (b:Prefix p n t z) :
    ∃ x<p^n, ∀ y<p^n, (p:ℤ)^t ∣ (y:ℤ)-x → (p:ℤ)^(t+1) ∣ z y-z x := by
  have g : ¬EveryFiber p n t z := fun v => late.not_gt (h.uniform_short odd long b v)
  unfold EveryFiber at g
  push Not at g
  exact g

theorem Feasible.mixed_fibers (odd:2<p) (long:t+3≤n) (late:p≤t) (early:t≤5)
    (h:Feasible p n (2*n+1) z) (b:Prefix p n t z) (moves:¬Prefix p n (t+1) z) :
    (∃ x<p^n, ∀ y<p^n, (p:ℤ)^t ∣ (y:ℤ)-x → (p:ℤ)^(t+1) ∣ z y-z x) ∧
    (∃ x<p^n, ∃ y<p^n, (p:ℤ)^t ∣ (y:ℤ)-x ∧ ¬(p:ℤ)^(t+1) ∣ z y-z x) := by
  refine ⟨h.fixed_fiber odd long late b,?_⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le long
  rw [show t+3+a=(a+3)+t by omega] at h b moves ⊢
  have no := h.no_delay (by omega) odd (by omega) early b moves
  unfold DecidedBy at no
  push Not at no
  exact no

#print axioms Feasible.uniform_short
#print axioms Feasible.fixed_fiber
#print axioms Feasible.mixed_fibers
end Torus.Pencil
