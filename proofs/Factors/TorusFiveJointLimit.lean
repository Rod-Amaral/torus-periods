import TorusFiveJointLink
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

theorem digit_bound (hq:0<q) (x:ℕ) : 0≤digit q (x%q) ∧ digit q (x%q)<(q:ℤ)^2 := by
  unfold digit
  have v := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (Nat.mod_lt x hq))
  rw [Nat.mul_succ] at v
  have w := Nat.mod_lt ((x%q)^2) hq
  constructor
  · positivity
  exact_mod_cast (show (x%q)^2%q+q*(x%q)<q^2 by rw [pow_two q];omega)

theorem side_bound (hq:0<q) (A:ℕ×ℕ) : 0≤side q A ∧ side q A<(q:ℤ)^3 := by
  obtain ⟨lo,hi⟩ := digit_bound hq A.2
  have v := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hi) (by positivity : 0≤(q:ℤ))
  rw [mul_add,mul_one,←pow_succ',show 2+1=3 by decide] at v
  have lt := Nat.mod_lt A.1 hq
  unfold side
  constructor
  · positivity
  omega

theorem aux_bound (hq:q.Prime) (b:ℕ) (A:ℕ×ℕ) :
    0≤aux q b A ∧ aux q b A<(q:ℤ)^(4*b) := by
  have pos := hq.pos
  induction b generalizing A with
  | zero => simp [aux]
  | succ b ih =>
    obtain ⟨lo,hi⟩ := ih (tail q A)
    obtain ⟨l,h⟩ := side_bound hq.pos A
    have le := h.trans_le (pow_le_pow_right₀ (by omega : (1:ℤ)≤q) (by decide : 3≤4))
    have v := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hi) (by positivity : 0≤(q:ℤ)^4)
    rw [mul_add,mul_one,←pow_add] at v
    rw [aux,Nat.mul_succ,add_comm (4*b)]
    constructor
    · positivity
    omega

theorem Link.integer (H:Link q a p k r s w A B C) (hq:q.Prime) (cop:Nat.Coprime q p)
    (wide:4*b≤k) (v:(p:ℤ)∣area r s w (aux q b A) (aux q b B) (aux q b C)) :
    Trace q b A B C := by
  have co : IsCoprime ((q:ℤ)^k) (p:ℤ) := by simpa using (cop.pow_left k).isCoprime
  let D := area r s w (aux q b A) (aux q b B) (aux q b C)
  have both : (q:ℤ)^k*p∣D := co.mul_dvd
    (dvd_sub (dvd_mul_of_dvd_left ⟨_,H.left⟩ _) (dvd_mul_of_dvd_right ⟨_,H.right⟩ _)) v
  have pos := hq.pos
  have hi (A:ℕ×ℕ) : aux q b A ≤ (q:ℤ)^k :=
    (aux_bound hq b A).2.le.trans (pow_le_pow_right₀ (by omega) wide)
  have small := area_small H.hr H.hs H.hw (aux_bound hq b A).1 (aux_bound hq b B).1
    (aux_bound hq b C).1 (hi A) (hi B) (hi C) (by positivity)
  have z : D=0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs both
    rw [←Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (by positivity : 0≤(q:ℤ)^k*p)]
    exact small
  unfold D area at z
  rw [H.left,H.right] at z
  apply mul_left_cancel₀ (by positivity : (q:ℤ)^k≠0)
  unfold area
  linear_combination z

#print axioms Link.integer
end Torus.PairCode
