import TorusFiveForestStart
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d s t k x y:ℕ} {f:ℕ→ZMod p} {A i l r:ZMod p}

theorem EvenSplit.bridge (odd:2<p) (ha:0<a) (E:EvenSplit p a (t+1+1) f)
    (D:Distributed p a s (t+1+1) z)
    (h:Feasible p (a+1+t+1+1) (2*(a+1)+1+s+t+1+1) z)
    (u:Linked p (a+1+t+1+1) s z f A) (large:p^(a+1+t+1)≤groupSize p (a+1+t+1+1) f A)
    (i:F) : Linked p (a+1+t+1) s (child z i) (f ∘ put i) A := by
  rw [Distributed] at D
  have g := (D i).wall odd ha (h.restrict i)
  rw [show a+(t+1)=a+1+t by omega] at g
  rw [EvenSplit] at E
  have e := E.2 i
  rw [EvenSplit] at e
  exact u.enter h g e.1 large

theorem EvenSplit.win (odd:2<p) (ha:0<a) (E:EvenSplit p a (t+1) f)
    (D:Distributed p a s (t+1) z)
    (h:Feasible p (a+1+t+1) (2*(a+1)+1+s+t+1) z)
    (u:Linked p (a+1+t+1) s z f A) (large:p^(a+1+t)≤groupSize p (a+1+t+1) f A) :
    ∃ x,Wins p a s t z f A x := by
  induction t generalizing z f with
  | zero => exact E.initial odd D h u large
  | succ t ih =>
    obtain ⟨i,hi⟩ := most_child (a+1+t+1) f A
    have B := E.bridge odd ha D h u large i
    have b : p^(a+1+t)≤groupSize p (a+1+t+1) (f ∘ put i) A := by
      apply Nat.le_of_mul_le_mul_left _ (prime p).pos
      rw [←pow_succ']
      exact large.trans hi
    rw [EvenSplit] at E
    rw [Distributed] at D
    obtain ⟨x,g⟩ := ih (E.2 i) (D i) (h.restrict i) B b
    exact ⟨_,g.lift h u b⟩

theorem EvenSplit.surplus (odd:2<p) (ha:0<a) (E:EvenSplit p a (t+1) f)
    (D:Distributed p a s (t+1) z)
    (v:Tint p (a+1+t+1) t z f)
    (h:Feasible p (a+1+t+1) (2*(a+1)+1+s+t+1) z)
    (u:∀ A:F, Linked p (a+1+t+1) s z f A) :
    ∃ A:F, p^(a+1+t)≤groupSize p (a+1+t+1) f A ∧ ∃ x,Wins p a s t z f A x ∧
      baseline p a t < massAbove p (a+1) s (a+1+t+1) z x := by
  induction t generalizing z f with
  | zero =>
    by_cases heavy:∃ A:F, p^(a+1+0)<groupSize p (a+1+0+1) f A
    · obtain ⟨A,lt⟩ := heavy
      obtain ⟨x,g⟩ := E.win odd ha D h (u A) lt.le
      exact ⟨A,lt.le,x,g,by have := g.2.2.2;omega⟩
    exact (heavy (E.double odd v h)).elim
  | succ t ih =>
    by_cases heavy:∃ A:F, p^(a+1+(t+1))<groupSize p (a+1+(t+1)+1) f A
    · obtain ⟨A,lt⟩ := heavy
      obtain ⟨x,g⟩ := E.win odd ha D h (u A) lt.le
      exact ⟨A,lt.le,x,g,by have := g.2.2.2;omega⟩
    push Not at heavy
    have all := even_totals (a+1+t+1) f heavy
    let i:F := 0
    have B := fun A:F => E.bridge odd ha D h (u A) (all A) i
    rw [EvenSplit] at E
    rw [Distributed] at D
    obtain ⟨A,large,x,g,strict⟩ := ih (E.2 i) (D i) (v.down h.lip i) (h.restrict i) B
    exact ⟨A,all A,_,g.lift h (u A) large,g.strict h (u A) (all A) strict⟩

#print axioms EvenSplit.win
#print axioms EvenSplit.surplus
end Torus.Pencil
