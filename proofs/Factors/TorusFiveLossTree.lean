import TorusFiveHolePrompt
import TorusFiveLossFlat
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}


variable {A N:ℕ} {Z:ℕ→ℤ}

def Carries (p a n k:ℕ) [Fact p.Prime] (z:ℕ→ℤ) :=
  ∃ u v, a=u+1 ∧ n=u+1+(v+1) ∧ Deficit p u v k z

theorem Below.return_loss (h:Feasible p A N Z) (u:Below p A N Z a n z) :
    Carries p a n k z → Carries p A N k Z := by
  induction u with
  | start => exact id
  | @branch a n z t i ih =>
    rintro ⟨c,b,rfl,rfl,g⟩
    exact ih ⟨c+1,b,rfl,by omega,Deficit.keep (t.valid h) g⟩
  | @lower a n z t q ih =>
    rintro ⟨c,b,rfl,rfl,g⟩
    exact ih ⟨c,b+1,rfl,rfl,Deficit.up (t.valid h).lip q g⟩

theorem Below.expense (h:Feasible p A N Z) (u:Below p A N Z a n z)
    (v:Carries p a n k z) : 2*A*(p-1)+k < N*(p-1)+1 := by
  obtain ⟨c,b,rfl,rfl,w⟩ := u.return_loss h v
  have g := w.bound h le_rfl
  rw [Nat.add_mul (c+1) (b+1),Nat.mul_assoc 2]
  omega

theorem Feasible.exit_cost (odd:2<p) (h:Feasible p (a+2) n z)
    (live:¬Quiet p (a+2) z) (flat:¬Active (root p z)) (q:Quiet p (a+1) (child z i)) :
    Carries p (a+2) n p z := by
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (h.high_odd odd)
  have he : n=a+2+(b+1) := by omega
  refine ⟨a+1,b,rfl,he,?_⟩
  rw [he] at h
  cases a with
  | zero => exact h.exit_two odd live flat q
  | succ a =>
    rw [show a+1+2+(b+1)=a+2+(b+1)+1 by omega] at h
    have v := h.exit_loss live flat q ((h.restrict i).narrow odd)
    rwa [show p-1+1=p by omega] at v

theorem Below.no_exit (odd:2<p) (h:Feasible p A N Z) (le:N≤2*A+1)
    (u:Below p A N Z (a+2) n z) (live:¬Quiet p (a+2) z)
    (flat:¬Active (root p z)) (i:F) : ¬Quiet p (a+1) (child z i) := by
  intro q
  have g := u.expense h ((u.valid h).exit_cost odd live flat q)
  have v := Nat.mul_le_mul_right (p-1) le
  rw [Nat.add_mul,one_mul] at v
  omega

#print axioms Below.expense
#print axioms Below.no_exit
end Torus.Pencil
