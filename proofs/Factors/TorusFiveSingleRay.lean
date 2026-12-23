import TorusFiveSingleFill
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem two_enum (li:l≠i) : (univ:Finset (ZMod 2))={i,l} :=
  (by decide : ∀ i l:ZMod 2,l≠i → (univ:Finset (ZMod 2))={i,l}) i l li

theorem Tint.cross_bit (v:Tint 2 (a+1) t z f) (li:l≠i)
    (hx:x<2^a) (hy:y<2^a) :
    matchAt 2 t 0 bit ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)) ↔
      f (put l y)≠f (put i x) := by
  let X:ℤ:=(put l y:ℤ)-put i x
  let E:ℤ:=((f (put l y)).val:ℤ)-(f (put i x)).val
  have g : z (put l y)-z (put i x) ≡ (2:ℤ)^t*E [ZMOD (2:ℤ)^(t+1)] :=
    v _ (put_lt i hx) _ (put_lt l hy)
  simp only [matchAt,Nat.cast_ofNat,ZMod.val_one,Int.natCast_one,mul_one,show 0+1+t=t+1 by omega]
  have eq : (2:ℤ)^t*E ≡ (2:ℤ)^t*X [ZMOD (2:ℤ)^(t+1)] ↔ E ≡ X [ZMOD 2] := by
    rw [pow_succ]
    exact ⟨Int.ModEq.mul_left_cancel' (pow_ne_zero _ (by decide:(2:ℤ)≠0)),fun h => h.mul_left'⟩
  rw [←show ((E:ZMod 2)=X) ↔ E ≡ X [ZMOD 2] from ZMod.intCast_eq_intCast_iff E X 2] at eq
  simp only [E,X,Int.cast_sub,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val] at eq
  have bit_eq := (by decide : ∀ i l A B:ZMod 2,l≠i → (B-A=l-i ↔ B≠A))
    i l (f (put i x)) (f (put l y)) li
  rw [←bit_eq,←eq]
  exact ⟨fun h => g.symm.trans h,fun h => g.trans h⟩

theorem Tint.cross_group (v:Tint 2 (a+1) t z f) (li:l≠i)
    (hx:x<2^a) (ex:f (put i x)=A) (ba:B≠A) :
    cross a t bit z i x=groupSize 2 a (f ∘ put l) B := by
  rw [cross,two_enum li,sum_pair li.symm,groupSize,card_filter]
  simp only [ne_eq,not_true_eq_false,false_and,↓reduceIte,sum_const_zero,zero_add]
  apply sum_congr rfl
  intro y hy
  simp only [v.cross_bit li hx (mem_range.mp hy),ne_eq,li,not_false_eq_true,true_and,
    Function.comp_apply,ex]
  simp only [(by decide : ∀ A B C:ZMod 2,B≠A → (¬C=A ↔ C=B)) A B (f (put l y)) ba]

theorem Tint.cross_later (v:Tint 2 (a+1) t z f) (hx:x<2^a)
    (out:∀ l:ZMod 2,l≠i → ∀ y<2^a, f (put l y)≠f (put i x)) (lt:t<d) :
    cross a d bit z i x=0 := by
  apply sum_eq_zero
  intro l _
  apply sum_eq_zero
  intro y hy
  apply ite_eq_right
  rintro ⟨li,w⟩
  apply out l li y (mem_range.mp hy)
  symm
  apply (v.diff (put_lt i hx) (put_lt l (mem_range.mp hy))).mpr
  apply ((w.of_dvd (pow_dvd_pow _ (show t+1≤0+1+d by omega))).dvd_iff).mpr
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ lt) _) _

#print axioms Tint.cross_group
#print axioms Tint.cross_later
end Torus.Pencil
