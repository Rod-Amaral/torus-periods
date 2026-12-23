import TorusFiveDigitRows
namespace Torus.TwoRows
open Finset
open scoped Classical
variable {p b d h : ℕ} [Fact p.Prime] {I : Type} {f : I → Point} {A B C : Point}
local notation "F" => ZMod p
variable {i j k:I}

def common (d:ℕ) (f:I → Point) : Prop := ∀ i j,(f i).2≡(f j).2 [ZMOD d]

theorem cut_cap (lt:d<b) (u:common (p^d) f) :
    Cap p (p^b) f ↔ Cap p (p^(b-d)) (cut (p^d) ∘ f) := by
  constructor
  · intro h i j k ij ik jk L
    exact h i j k ij ik jk ((cut_line lt (u j i) (u k i)).mpr L)
  intro h i j k ij ik jk L
  exact h i j k ij ik jk ((cut_line lt (u j i) (u k i)).mp L)

theorem too_many [Fintype I] (big:p+1<Fintype.card I) (h:Cap p (p^b) f) :
    ¬common (p^b) f := by
  intro u
  have large : 2<(univ:Finset I).card := by
    rw [card_univ];have := (Tree.prime p).two_le;omega
  obtain ⟨i,_,j,_,k,_,a,c,g⟩ := two_lt_card.mp large
  exact h i j k a c g (flat_row (u j i) (u k i))

theorem first_pos [Fintype I] (big:p+1<Fintype.card I) (h:Cap p (p^b) f) :
    ∃ d:ℕ, d<b ∧ common (p^d) f ∧ Mixed p (p^(b-d)) (cut (p^d) ∘ f) := by
  obtain ⟨k,lt,lo,hi⟩ := first_break (P:=fun t => common (p^t) f)
    (by simp [common,Int.modEq_one]) (too_many big h)
  refine ⟨k,lt,lo,(cut_cap lt lo).mp h,?_⟩
  by_contra! same
  apply hi
  intro i j
  rw [pow_succ,←cast_y (Nat.pow_pos (Tree.prime p).pos) (lo i j)]
  exact same i j

theorem plane_end [Fintype I] (odd:2<p) (big:p+1<Fintype.card I) (h:Cap p (p^b) f) :
    2≤b := by
  obtain ⟨d,lt,_⟩ := first_pos big h
  by_contra! small
  rw [show b=1 by omega,pow_one] at h
  let e := (Fintype.equivFin I).symm
  have g : HasCap p p (Fintype.card I) :=
    ⟨f ∘ e,fun _ _ _ a c d => h _ _ _ (e.injective.ne a) (e.injective.ne c) (e.injective.ne d)⟩
  have u := le_tau (Tree.prime p).pos g
  rw [plane p (Tree.prime p) odd] at u
  omega

def forked (p d:ℕ) (f:I → Point) (u v:ZMod p) : Prop :=
  u≠v ∧ (∀ i,digit p d (f i)=u ∨ digit p d (f i)=v) ∧
  (∀ i j,digit p d (f i)=digit p d (f j) → col p (f i)=col p (f j) → i=j)

theorem branches [Fintype I] (odd:2<p) (big:p+1<Fintype.card I) (h:Cap p (p^b) f) :
    ∃ d:ℕ, d+2≤b ∧ common (p^d) f ∧ ∃ u v:ZMod p, forked p (p^d) f u v := by
  obtain ⟨d,lt,lo,mid⟩ := first_pos big h
  have len := plane_end odd big mid.ok
  obtain ⟨i,j,dif⟩ := mid.two
  exact ⟨d,by omega,lo,_,_,dif,mid.two_rows big dif,fun _ _ => mid.inject⟩

#print axioms branches
end Torus.TwoRows
