import TorusFiveMinimum

/-! Prefix a digit to any compatible function. -/
namespace Torus.Pencil
open Torus.Tree Torus.Digits
variable {p a b x y z : ℕ} [Fact p.Prime] {w : ℕ → ℤ}

def spread (p : ℕ) (w : ℕ → ℤ) (x : ℕ) :=
  digit p (x%p) + (p:ℤ)^stride p * w (x/p)

def pair (_p : ℕ) (w : ℕ → ℤ) (x : ℕ) : Point := (x, w x)

omit [Fact p.Prime] in
theorem spread_diff (h : x%p = y%p) :
    spread p w x - spread p w y = (p:ℤ)^stride p * (w (x/p) - w (y/p)) := by
  simp only [spread,h,mul_sub,add_sub_add_left_eq_sub]

theorem spread_shared (hw : Lip p w) {i : ℕ} (d : (p:ℤ)^(i+1) ∣ (x:ℤ)-y) :
    (p:ℤ)^(i+stride p) ∣ spread p w x-spread p w y := by
  have hm : x%p = y%p := by
    have e := mod_nat.mp ((pow_dvd_pow _ (show 1 ≤ i+1 by omega)).trans d)
    rw [pow_one] at e
    exact e.symm
  rw [diff_digit hm,pow_succ'] at d
  rw [spread_diff hm,add_comm,pow_add]
  exact mul_dvd_mul_left _ (hw (Int.dvd_of_mul_dvd_mul_left
    (Int.natCast_ne_zero.mpr (prime p).ne_zero) d))

theorem spread_lip (hw : Lip p w) : Lip p (spread p w) := by
  intro j u v hd
  cases j with
  | zero => simp
  | succ i =>
    exact (pow_dvd_pow _ (show i + 1 ≤ i + stride p by unfold stride; split <;> omega)).trans
      (spread_shared hw hd)

omit [Fact p.Prime] in
theorem head_digit (w : ℕ → ℤ) (x : ℕ) :
    spread p w x ≡ (x:ℤ)^2 [ZMOD p] := by
  rw [spread]
  exact (low_dvd (dvd_pow_self _ (show stride p ≠ 0 by unfold stride; split <;> decide))).trans
    (digit_mod p x)

theorem apart (d : x%p ≠ y%p) :
    ¬ (p:ℤ)^(stride p-1) ∣ spread p w x - spread p w y := by
  have hp := prime p
  intro he
  rw [← Int.modEq_iff_dvd, spread, spread] at he
  have hd : digit p (y%p) ≡ digit p (x%p) [ZMOD (p:ℤ)^(stride p-1)] :=
    (low_dvd (pow_dvd_pow _ (Nat.sub_le (stride p) 1))).symm.trans
      (he.trans (low_dvd (pow_dvd_pow _ (Nat.sub_le (stride p) 1))))
  by_cases h : p = 2
  · subst p
    have hx : x%2 = 0 ∨ x%2 = 1 := by omega
    have hy : y%2 = 0 ∨ y%2 = 1 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      rw [hx, hy] at hd <;> first | omega | revert hd; decide
  · have nat (u : ℕ) : digit p (u%p) = ↑((u%p)^2%p + p*(u%p)) := by
      simp [digit]
    rw [nat, nat, show stride p-1 = 2 by simp [stride,h], ← Int.natCast_pow,
      Int.natCast_modEq_iff] at hd
    have small (u : ℕ) : (u%p)^2%p + p*(u%p) < p^2 := by
      have hh := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (Nat.mod_lt u hp.pos))
      rw [Nat.mul_succ] at hh
      rw [pow_two p]
      have := Nat.mod_lt ((u%p)^2) hp.pos
      omega
    have eq := hd.eq_of_lt_of_lt (small y) (small x)
    have lower := congrArg (· % p) eq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_mod] at lower
    have ee := Nat.add_left_cancel (lower ▸ eq : (x%p)^2 % p + p*(y%p) = (x%p)^2 % p + p*(x%p))
    exact d (Nat.eq_of_mul_eq_mul_left hp.pos ee).symm

theorem three_digits (ha : 1 ≤ a) (hb : 1 ≤ b)
    (dxy : x%p ≠ y%p) (dxz : x%p ≠ z%p) (dyz : y%p ≠ z%p) :
    ¬Digits.Flat ((p:ℤ)^a) ((p:ℤ)^b) (pair p (spread p w) x) (pair p (spread p w) y) (pair p (spread p w) z) := by
  have hp := prime p
  rintro ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩
  have ha' := dvd_pow_self (p:ℤ) (show a ≠ 0 by omega)
  have hb' := dvd_pow_self (p:ℤ) (show b ≠ 0 by omega)
  cases a with
  | zero => omega
  | succ a =>
    have hy' := (hy.of_dvd hb').trans ((head_digit w y).sub (head_digit w x))
    have hw' := (hw.of_dvd hb').trans ((head_digit w z).sub (head_digit w x))
    have det := ((hx.of_dvd ha').mul hw').sub (hy'.mul (hz.of_dvd ha'))
    simp only [pair,e,sub_self] at det
    have hd : (p:ℤ) ∣ ((y:ℤ)-x)*(z-x)*(z-y) := by
      convert Int.modEq_zero_iff_dvd.mp det.symm using 1
      ring
    have prime := Nat.prime_iff_prime_int.mp hp
    rw [prime.dvd_mul, prime.dvd_mul, ← Int.modEq_iff_dvd, ← Int.modEq_iff_dvd,
        ← Int.modEq_iff_dvd, Int.natCast_modEq_iff, Int.natCast_modEq_iff,
        Int.natCast_modEq_iff] at hd
    exact hd.elim (fun h => h.elim dxy dxz) dyz


#print axioms spread_lip
#print axioms three_digits
end Torus.Pencil
