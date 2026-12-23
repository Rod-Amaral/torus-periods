import TorusFiveHoleRoute
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}

theorem Feasible.high_odd (odd:2<p) (h:Feasible p (a+1) n z) : a+1<n := by
  by_contra! no
  exact low_impossible odd (h.raise_height no)

theorem Route.cost (odd:2<p) (walk:Route p a z k) (h:Feasible p (a+1) n z) :
    2*(a+1)*(p-1)+k ≤ n*(p-1)+1 := by
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (h.high_odd odd)
  rw [show n=a+1+(b+1) by omega] at h ⊢
  have g := walk.limit odd h
  rw [Nat.add_mul (a+1) (b+1),Nat.mul_assoc 2]
  omega

theorem Route.critical (odd:2<p) (walk:Route p a z k)
    (h:Feasible p (a+1) (2*(a+1)+1) z) : k≤p := by
  have t := walk.cost odd h
  rw [Nat.add_mul,one_mul] at t
  omega

theorem Route.ternary (walk:Route 3 a z k)
    (h:Feasible 3 (a+1) n z) : 2*(a+1)+k/2 ≤ n := by
  have := walk.cost (by decide) h
  omega

theorem Feasible.walk (odd:2<p) (h:Feasible p (a+1) n z) : ∃ k, Route p a z k := by
  induction n generalizing a z with
  | zero => have := h.high_odd odd; omega
  | succ n ih =>
    by_cases q:Quiet p (a+1) z
    · obtain ⟨k,w⟩ := ih (h.cut q)
      exact ⟨k,.drop q w⟩
    by_cases act:Active (root p z)
    · cases a with
      | zero => exact ⟨1,.endAt act⟩
      | succ a =>
        obtain ⟨i,l,li,e⟩ := h.duplicate odd
        obtain ⟨k,w⟩ := ih (h.restrict i)
        exact ⟨k+1,.use act li e w⟩
    have ne : ¬∀ i:F, Quiet p a (child z i) :=
      fun g => q (all_quiet h.lip act g)
    obtain ⟨i,v⟩ := not_forall.mp ne
    cases a with
    | zero => exact (v (zero_quiet p _)).elim
    | succ a =>
      obtain ⟨k,w⟩ := ih (h.restrict i)
      exact ⟨k,.follow act v w⟩

#print axioms Route.critical
#print axioms Route.ternary
#print axioms Feasible.walk
end Torus.Pencil
