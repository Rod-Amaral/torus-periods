import TorusFiveForestWall
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d s t k x y:ℕ} {f:ℕ→ZMod p} {A i l r:ZMod p}

def EvenSplit (p a:ℕ) [Fact p.Prime] : ℕ → (ℕ→ZMod p) → Prop
 | 0,f => ∃ c:ZMod p, Solid p (a+1) f c
 | t+1,f => Moves p (a+1+t+1) f ∧ ∀ i:ZMod p, EvenSplit p a t (f ∘ put i)

def Distributed (p a s:ℕ) [Fact p.Prime] : ℕ → (ℕ→ℤ) → Prop
 | 0,z => CanCut p a s z
 | t+1,z => ∀ i:ZMod p, Distributed p a s t (child z i)

theorem Distributed.wall (odd:2<p) (ha:0<a) (D:Distributed p a s t z)
    (h:Feasible p (a+1+t) (2*(a+1)+1+s+t) z) : Crowded p (a+t) s z := by
  induction t generalizing z with
  | zero => rw [Distributed] at D; exact D.crowded odd ha h
  | succ t ih =>
    rw [Distributed] at D
    rw [show a+1+(t+1)=a+t+2 by omega] at h
    apply Crowded.up h
    intro i
    apply ih (D i)
    rw [show a+1+t=a+t+1 by omega]
    exact h.restrict i

theorem EvenSplit.external (E:EvenSplit p a (t+1) f) (pres:Present p (a+1+t) (f ∘ put i) A) :
    ∃ l:F,l≠i ∧ ∃ y<p^(a+1+t),f (put l y)≠A := by
  by_contra! no
  rw [EvenSplit] at E
  cases t with
  | zero =>
    have w := E.2 i
    rw [EvenSplit] at w
    obtain ⟨C,c⟩ := w
    obtain ⟨x,hx,h⟩ := pres
    have e : C=A := (c _ hx).symm.trans h
    have all : Solid p (a+1+1) f A := by
      intro u hu
      obtain ⟨l,y,hy,rfl⟩ := breakdown hu
      by_cases li:l=i
      · subst l;exact (c _ hy).trans e
      exact no _ li _ hy
    obtain ⟨_,hx,_,hy,ne⟩ := E.1
    exact ne ((all _ hx).trans (all _ hy).symm)
  | succ t =>
    obtain ⟨l,li⟩ := exists_ne i
    have w := E.2 l
    rw [EvenSplit] at w
    obtain ⟨_,hx,_,hy,ne⟩ := w.1
    exact ne ((no l li _ hx).trans (no l li _ hy).symm)

theorem EvenSplit.descend (E:EvenSplit p a (t+1) f)
    (v:Tint p (a+1+t+1) t z f) (h:Feasible p (a+1+t+1) n z)
    (open':∀ A:F, Present p (a+1+t+1) f A →
      ∀ j, t+1≤j → j<s → RoomAt p (a+1+t) j z f A) :
    ∀ A:F, Present p (a+1+t) (f ∘ put i) A →
      ∀ j, t≤j → j<s → RoomAt p (a+t) j (child z i) (f ∘ put i) A := by
  intro A pres j hj lt
  obtain ⟨l,li,y,hy,ne⟩ := E.external pres
  rw [show a+1+t=a+t+1 by omega] at v h hy open' pres
  rcases hj.eq_or_lt with rfl|b
  · exact v.open_at h li hy ne
  obtain ⟨x,hx,e⟩ := pres
  exact (open' A ⟨_,put_lt i hx,e⟩ _ b lt).down h.lip i

theorem EvenSplit.distribute (E:EvenSplit p a (t+1) f)
    (v:Tint p (a+1+t+1) t z f) (h:Feasible p (a+1+t+1) n z)
    (open':∀ A:F, Present p (a+1+t+1) f A →
      ∀ j, t+1≤j → j<s → RoomAt p (a+1+t) j z f A) :
    Distributed p a s (t+1) z := by
  induction t generalizing z f n with
  | zero =>
    rw [Distributed]
    intro i
    have rooms := E.descend (i:=i) v h open'
    rw [EvenSplit] at E
    have D := E.2 i
    rw [Distributed]
    rw [EvenSplit] at D
    obtain ⟨C,c⟩ := D
    have g : Present p (a+1) (f ∘ put i) C :=
      ⟨_,Nat.pow_pos (prime p).pos,c 0 (Nat.pow_pos (prime p).pos)⟩
    exact fun j lt => (rooms C g j (Nat.zero_le _) lt).fill c
  | succ t ih =>
    rw [Distributed]
    intro i
    have rooms := E.descend (i:=i) v h open'
    rw [EvenSplit] at E
    apply ih (E.2 i) (v.down h.lip i) ((h.raise_height (Nat.le_succ n)).restrict i)
    rw [show a+(t+1)=a+1+t by omega] at rooms
    exact rooms

#print axioms Distributed.wall
#print axioms EvenSplit.distribute
end Torus.Pencil
