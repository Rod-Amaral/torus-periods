import TorusFiveBraidDivide

namespace Torus.Paired.Braid
open Finset Tall Shear
open scoped Classical
variable {a p n : ℕ} [Fact p.Prime] (B : Board a p n)

variable (f:Idx a p→Point)

def Independent (a p:ℕ) (f:Idx a p→Point) :=
  ∀ g:ZMod p→ZMod p, ∀ i j k, i≠j→i≠k→j≠k→
    col p (f i)=g (low p (f i)) → col p (f j)=g (low p (f j)) →
    col p (f k)=g (low p (f k)) → ¬Line (W a) (H a) (f i) (f j) (f k)

def Inner (a p n:ℕ) (f:Idx a p→Point) :=
  ∀ i j k, i≠j→i≠k→j≠k→low p (f j)=low p (f i) → low p (f k)=low p (f i) →
    ¬Line (W a*p) (H a*n) (reduce p (f i)) (reduce p (f j)) (reduce p (f k))

theorem factor (co:Nat.Coprime 2 (p*n)) (ha:1≤a) :
    Cap (W a*p) (H a*(p*n)) f ↔ Independent a p f ∧ Inner a p n f := by
  have cop:Nat.Coprime 2 (p*(p*n)) := (Nat.Coprime.of_dvd_right (dvd_mul_right p n) co).mul_right co
  have ht:H a*(p*n)=p*(H a*n):=by ring
  constructor
  · intro h
    let B:Board a p (p*n):=⟨f,h⟩
    constructor
    · intro g i j k ij ik jk si sj sk L
      obtain ⟨_,r,hi,hj,hk⟩:=B.within cop ha L
      exact no_three r g hi hj hk ij ik jk si sj sk
    intro i j k ij ik jk e d L
    apply h i j k ij ik jk
    rw [ht]
    exact (lower_vertical e d).mpr L
  rintro ⟨sel,inner⟩ i j k ij ik jk L
  have d:Nat.Coprime (W a*H a) (p*(p*n)):=(cop.pow_left _).mul_left (cop.pow_left _)
  obtain ⟨l,r⟩:=(Torus.split d _ _ _).mp L
  rcases shadow r with ⟨e,t⟩|⟨g,si,sj,sk⟩
  · rw [ht] at L
    exact inner i j k ij ik jk e t ((lower_vertical e t).mp L)
  exact sel g i j k ij ik jk si sj sk l

#print axioms factor
end Torus.Paired.Braid
