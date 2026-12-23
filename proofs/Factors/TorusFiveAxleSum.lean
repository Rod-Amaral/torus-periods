import TorusFiveAxleBase
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem cross_other (li:l≠i) (d x a:ℕ) (z:ℕ→ℤ) :
    cross a d bit z i x =
    ∑ y∈range (2^a), if Exact 2 d (z (put l y)-z (put i x)) then 1 else 0 := by
  rw [cross,two_enum li,sum_pair li.symm]
  simp only [ne_eq,not_true_eq_false,false_and,↓reduceIte,sum_const_zero,zero_add]
  apply sum_congr rfl
  intro y _
  simp only [match_two li,li,not_false_eq_true,true_and,Exact,Nat.cast_ofNat]

def token (d:ℕ) (w:ℤ) : ℕ := if Exact 2 d w then 1 else 0

theorem cross_bits (li:l≠i) (d x a:ℕ) (z:ℕ→ℤ) :
    cross (a+1) d bit z i x =
    (∑ y∈range (2^a), token d (z (put l (put (0:ZMod 2) y))-z (put i x)))+
    (∑ y∈range (2^a), token d (z (put l (put bit y))-z (put i x))) := by
  rw [cross_other li,sum_digits,two_enum (one_ne_zero:bit≠0),sum_pair zero_ne_one]
  rfl

theorem cross_stable (li:l≠i) (x:ℕ)
    (g:∀ y<2^a,(2:ℤ)^(d+1) ∣ z (put l y)-z (put l 0)) :
    cross a d bit z i x=2^a*token d (z (put l 0)-z (put i x)) := by
  rw [cross_other li]
  have e (y:ℕ) (hy:y∈range (2^a)) : Exact 2 d (z (put l y)-z (put i x)) ↔
      Exact 2 d (z (put l 0)-z (put i x)) := by
    have q := g y (mem_range.mp hy)
    have r := (pow_dvd_pow _ (Nat.le_succ d)).trans q
    simp only [Exact,Nat.cast_ofNat,show z (put l y)-z (put i x)=
      z (put l y)-z (put l 0)+(z (put l 0)-z (put i x)) by ring,dvd_add_right q,dvd_add_right r]
  apply Eq.trans (b:=∑ _y∈range (2^a),token d (z (put l 0)-z (put i x)))
  · apply sum_congr rfl
    intro y hy
    simp only [token,e y hy]
  rw [sum_const,card_range,smul_eq_mul]

theorem cross_stable_pair (li:l≠i)
    (g:∀ j:ZMod 2,∀ y<2^a,(2:ℤ)^(d+1) ∣ z (put l (put j y))-z (put l (put j 0))) (x:ℕ) :
    cross (a+1) d bit z i x=2^a*token d (z (put l (put (0:ZMod 2) 0))-z (put i x))+
      2^a*token d (z (put l (put bit 0))-z (put i x)) := by
  have move (j:ZMod 2) : (∑ y∈range (2^a), token d (z (put l (put j y))-z (put i x)))=
      2^a*token d (z (put l (put j 0))-z (put i x)) := by
    apply Eq.trans (b:=∑ _y∈range (2^a),token d (z (put l (put j 0))-z (put i x)))
    · apply sum_congr rfl
      intro y hy
      have q := g j y (mem_range.mp hy)
      have r := (pow_dvd_pow _ (Nat.le_succ d)).trans q
      simp only [token,Exact,Nat.cast_ofNat,show z (put l (put j y))-z (put i x)=
        z (put l (put j y))-z (put l (put j 0))+(z (put l (put j 0))-z (put i x)) by ring,
        dvd_add_right q,dvd_add_right r]
    rw [sum_const,card_range,smul_eq_mul]
  rw [cross_bits li,move,move]

#print axioms cross_stable_pair
end Torus.Pencil
