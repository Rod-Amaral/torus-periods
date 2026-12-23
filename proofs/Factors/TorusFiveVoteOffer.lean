import TorusFiveVoteRay
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d t k:ℕ} {f:ℕ→ZMod p} {A B C i j l r:ZMod p}

def Solo {p:ℕ} (W:ZMod p→Prop) (A:ZMod p) := ∀ C, W C → C=A

structure Vote (p a:ℕ) (f:ℕ→ZMod p) (W:ZMod p→Prop) : Prop where
  any : ∃ A, W A
  here : ∀ A, W A → Present p a f A
  only : ∀ A, Solo W A → ∃ B, B≠A ∧ Majority p a f B

structure Poll (p a:ℕ) [Fact p.Prime] (f:ℕ→ZMod p) (V:ZMod p→ZMod p→Prop) : Prop where
  some_move : ∃ i:ZMod p, Moves p a (f ∘ put i)
  vote : ∀ i:ZMod p, Moves p a (f ∘ put i) → Vote p a (f ∘ put i) (V i)
  agrees : ∀ i A, Moves p a (f ∘ put i) → Solo (V i) A →
    ∀ B, Majority p a (f ∘ put i) B → ∀ j C:ZMod p, Solid p a (f ∘ put j) C → B=C

variable {V:ZMod p→ZMod p→Prop} {W:ZMod p→Prop}

theorem Poll.advance (g:Poll p a f V) (m:Moves p a (f ∘ put i)) :
    ∃ B:F, V i B ∧ Beyond p a f i B := by
  obtain ⟨A,u⟩ := (g.vote i m).any
  by_cases out:Beyond p a f i A
  · exact ⟨A,u,out⟩
  by_contra! no
  have solo : Solo (V i) A := fun C v => Beyond.unique (no C v) out
  obtain ⟨B,n,h⟩ := (g.vote i m).only A solo
  unfold Beyond at out
  push Not at out
  exact n (g.agrees i A m solo B h (i+1) A (out _ (by simp)))

theorem Poll.support (g:Poll p a f V) (m:Moves p a (f ∘ put i))
    (alone:Solo W A) (up:∀ u B, V u B → Beyond p a f u B → W B) :
    Present p a (f ∘ put i) A := by
  obtain ⟨B,v,w⟩ := g.advance m
  rw [←alone B (up i B v w)]
  exact (g.vote i m).here B v

theorem Poll.force (_g:Poll p a f V) (ho:2<p) (_m:Moves p a (f ∘ put i))
    (alone:Solo W A) (up:∀ u B, V u B → Beyond p a f u B → W B)
    (bad:¬Solo (V i) A) :
    ∃ B, B≠A ∧ Majority p (a+1) f B := by
  unfold Solo at bad
  push Not at bad
  obtain ⟨B,v,ba⟩ := bad
  exact ⟨B,ba,Beyond.blocked ho (fun out => ba (alone B (up i B v out)))⟩

theorem Poll.with_solid (g:Poll p a f V)
    (single:∀ u:F, Moves p a (f ∘ put u) → Solo (V u) A)
    (fixed:Solid p a (f ∘ put j) C) :
    ∃ B, B≠A ∧ Majority p (a+1) f B := by
  obtain ⟨i,m⟩ := g.some_move
  obtain ⟨B,n,h⟩ := (g.vote i m).only A (single i m)
  have e := g.agrees i A m (single i m) B h j C fixed
  subst C
  refine ⟨B,n,all_majority (fun u => ?_)⟩
  by_cases o:Moves p a (f ∘ put u)
  · obtain ⟨D,_,v⟩ := (g.vote u o).only A (single u o)
    rwa [g.agrees u A o (single u o) D v j B fixed] at v
  have same : Solid p a (f ∘ put u) (f (put u 0)) := by
    intro x hx
    by_contra no
    exact o ⟨x,hx,0,Nat.pow_pos (prime p).pos,no⟩
  rw [g.agrees i A m (single i m) B h u _ same]
  exact same.many

#print axioms Poll.with_solid
end Torus.Pencil
