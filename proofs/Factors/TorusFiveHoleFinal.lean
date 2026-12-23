import TorusFiveHolePrompt
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}
variable {L:ℕ}

theorem Prompt.bound (odd:2<p) (h:Feasible p (a+1) n z)
    (fast:Prompt p L (a+1) n z) :
    2*(a+1)*(p-1)*L+(a+1)≤(n*(p-1)+1)*L := by
  obtain ⟨k,g,e⟩ := fast.path odd h Below.start le_rfl (.inr rfl)
  have f := Nat.mul_le_mul_right L (g.cost odd h)
  rw [Nat.add_mul] at f
  omega

theorem Prompt.ternary (h:Feasible 3 (a+1) n z) (fast:Prompt 3 1 (a+1) n z) :
    5*(a+1)/2 ≤ n := by
  have := fast.bound (by decide) h
  omega

theorem Feasible.waiting (odd:2<p) (h:Feasible p (a+1) n z)
    (small:(n*(p-1)+1)*L<2*(a+1)*(p-1)*L+(a+1)) :
    ∃ b m w, Below p (a+1) n z b m w ∧ Feasible p b m w ∧ L<b ∧ ¬Quiet p b w ∧
      ∀ j<L, ∀ x y:ℕ, (p:ℤ)^j ∣ (y:ℤ)-x → (p:ℤ)^(j+1) ∣ w y-w x := by
  have g : ¬Prompt p L (a+1) n z := fun f => small.not_ge (f.bound odd h)
  unfold Prompt at g
  push Not at g
  obtain ⟨b,m,w,u,live,lag⟩ := g
  have H := u.valid h
  refine ⟨b,m,w,u,H,lt_of_not_ge (fun e => live (lag.stop H.lip e)),live,?_⟩
  exact fun _ lt _ _ dv => lag.deep H.lip lt dv

theorem Feasible.waiting_critical (odd:2<p) (h:Feasible p (a+1) (2*(a+1)+1) z)
    (long:p*L<a+1) :
    ∃ b m w, Below p (a+1) (2*(a+1)+1) z b m w ∧ Feasible p b m w ∧ L<b ∧ ¬Quiet p b w ∧
      ∀ j<L, ∀ x y:ℕ, (p:ℤ)^j ∣ (y:ℤ)-x → (p:ℤ)^(j+1) ∣ w y-w x := by
  apply h.waiting odd
  rw [Nat.add_mul (2*(a+1)),one_mul,add_assoc,Nat.sub_add_cancel (by omega : 1≤p),Nat.add_mul]
  omega

#print axioms Prompt.bound
#print axioms Prompt.ternary
#print axioms Feasible.waiting
#print axioms Feasible.waiting_critical
end Torus.Pencil
