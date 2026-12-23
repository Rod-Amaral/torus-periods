import TorusFiveHoleLag
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}
variable {L t:ℕ}

inductive Below (p:ℕ) [Fact p.Prime] (A N:ℕ) (Z:ℕ→ℤ) :
    ℕ → ℕ → (ℕ→ℤ) → Prop
 | start : Below p A N Z A N Z
 | branch {a n:ℕ} {z:ℕ→ℤ} (u:Below p A N Z (a+1) (n+1) z) (i:ZMod p) :
     Below p A N Z a n (child z i)
 | lower {a n:ℕ} {z:ℕ→ℤ} (u:Below p A N Z a (n+1) z) (q:Quiet p a z) :
     Below p A N Z a n (Torus.Tree.cut p a z)

variable {A N:ℕ} {Z:ℕ→ℤ}

theorem Below.valid (u:Below p A N Z a n z) (h:Feasible p A N Z) :
    Feasible p a n z := by
  induction u with
  | start => exact h
  | branch _ i ih => exact ih.restrict i
  | lower _ q ih => exact ih.cut q

def Prompt (p L A N:ℕ) [Fact p.Prime] (Z:ℕ→ℤ) :=
  ∀ ⦃a n:ℕ⦄ ⦃z:ℕ→ℤ⦄, Below p A N Z a n z → ¬Quiet p a z → ¬Lag p z L

theorem Prompt.path (odd:2<p) (h:Feasible p A N Z) (fast:Prompt p L A N Z)
    (u:Below p A N Z (a+1) n z) (le:t≤L)
    (live:¬Lag p z (min t (a+1)) ∨ t=L) :
    ∃ k, Route p a z k ∧ a+1+L≤k*L+t := by
  induction n generalizing a z t with
  | zero => have := (u.valid h).high_odd odd; omega
  | succ n ih =>
    have H := u.valid h
    by_cases q:Quiet p (a+1) z
    · have eq : t=L := live.resolve_left (fun g => g (Quiet.lag q H.lip (min_le_right _ _)))
      obtain ⟨k,w,hk⟩ := ih (u.lower q) le_rfl (.inr rfl)
      exact ⟨k,.drop q w,by omega⟩
    have short : ¬Lag p z (min t (a+1)) := by
      rcases live with g|rfl
      · exact g
      rcases le_total t (a+1) with l|l
      · rw [min_eq_left l]
        exact fast u q
      rw [min_eq_right l]
      exact fun g => q (g.stop H.lip le_rfl)
    cases t with
    | zero => exact (short (by rw [Nat.zero_min,Lag]; trivial)).elim
    | succ t =>
      by_cases act:Active (root p z)
      · cases a with
        | zero => exact ⟨1,.endAt act,by rw [one_mul];omega⟩
        | succ a =>
          obtain ⟨i,l,li,e⟩ := H.duplicate odd
          obtain ⟨k,w,hk⟩ := ih (u.branch i) le_rfl (.inr rfl)
          exact ⟨k+1,.use act li e w,by rw [Nat.succ_mul];omega⟩
      rw [Nat.succ_min_succ,Lag] at short
      obtain ⟨i,g⟩ := not_forall.mp (fun all => short ⟨act,all⟩)
      have nq : ¬Quiet p a (child z i) :=
        fun q => g (Quiet.lag q (Lip.sub H.lip i) (min_le_right _ _))
      cases a with
      | zero => exact (nq (zero_quiet p _)).elim
      | succ a =>
        obtain ⟨k,w,hk⟩ := ih (u.branch i) (show t≤L by omega) (.inl g)
        exact ⟨k,.follow act nq w,by omega⟩

#print axioms Prompt.path
end Torus.Pencil
