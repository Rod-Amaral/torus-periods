import TorusSmallBlock

/-! Concatenate two-digit words, separating consecutive blocks by one extra digit. -/
namespace Torus.Short
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

open Digits Cube

variable (C : Table p)

def pack : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, x => encode p 1 x
  | a+2, x => code C (x%(p^2)) + (p:ℤ)^5 * pack a (x/(p^2))

def digit (p : ℕ) [Fact p.Prime] (x : ℕ) : Fin (p^2) := ⟨x%(p^2),Nat.mod_lt _ (Nat.pow_pos (Tree.prime p).pos)⟩
def pt (a x : ℕ) : Point := (x,pack C a x)

variable {a x y z k : ℕ}

theorem first_x (a x : ℕ) : (pt C a x).1 ≡ (digit p x).val [ZMOD (p:ℤ)^2] := by
  rw [← Int.natCast_pow]
  exact (Int.natCast_modEq_iff.mpr (show x ≡ x%(p^2) [MOD (p^2)] from (Nat.mod_mod _ _).symm))

theorem first_y (a x : ℕ) : pack C (a+2) x ≡ code C (digit p x) [ZMOD (p:ℤ)^4] := by
  rw [pack]
  exact low_dvd (pow_dvd_pow (p:ℤ) (by decide : 4 ≤ 5))

omit [Fact p.Prime] in
theorem pull (a : ℕ) (h : x%(p^2) = y%(p^2)) :
    pack C (a+2) x - pack C (a+2) y = (p:ℤ)^5*(pack C a (x/(p^2))-pack C a (y/(p^2))) := by
  rw [pack,pack,h,mul_sub,add_sub_add_left_eq_sub]

theorem shared1 (a : ℕ) (h : (p:ℤ) ∣ (x:ℤ)-y) :
    (p:ℤ) ∣ pack C (a+2) x-pack C (a+2) y := by
  have e : (digit p y).val%p = (digit p x).val%p := by
    have e' : y ≡ x [MOD p] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h)
    simp only [digit,Nat.mod_mod_of_dvd _ (show p ∣ (p^2) from dvd_pow_self _ (by decide))]
    exact e'
  apply (((first_y C a x).sub (first_y C a y)).of_dvd (dvd_pow_self (p:ℤ) (by decide : 4 ≠ 0))).dvd_iff.mpr
  by_cases eq : digit p y = digit p x
  · rw [eq]; simp
  have dy : Cube.factor p (digit p y) (digit p x) ∣ code C (digit p x)-code C (digit p y) := (C.pairs _ _ eq).1
  rwa [Cube.factor,ite_eq_left e] at dy

theorem suffix (h : (p:ℤ)^(k+2) ∣ (x:ℤ)-y) :
    x%(p^2) = y%(p^2) ∧ (p:ℤ)^k ∣ (↑(x/(p^2)):ℤ)-↑(y/(p^2)) := by
  have q : x%(p^2) = y%(p^2) := ((mod_nat.mp h).symm.of_dvd
    (pow_dvd_pow _ (show 2 ≤ k+2 by omega) : p^2 ∣ p^(k+2)))
  rw [diff_digit q, Int.natCast_pow, pow_add, mul_comm ((p:ℤ)^k) _] at h
  exact ⟨q,Int.dvd_of_mul_dvd_mul_left (pow_ne_zero 2 (nz p)) h⟩

theorem shared (h : (p:ℤ)^k ∣ (x:ℤ)-y) : (p:ℤ)^k ∣ pack C a x-pack C a y := by
  induction k using Nat.strongRecOn generalizing a x y with
  | ind k ih =>
    match a with
    | 0 => simp [pack]
    | 1 =>
      rw [pack,pack]
      exact (pow_dvd_pow (p:ℤ) (show k ≤ stride p * k by unfold stride; split <;> omega)).trans
        (Digits.shared h)
    | a+2 =>
      match k with
      | 0 => simp
      | 1 => rw [pow_one] at h ⊢; exact shared1 C a h
      | k+2 =>
        obtain ⟨q,hh⟩ := suffix h
        rw [pull C a q,pow_add,mul_comm ((p:ℤ)^k)]
        exact mul_dvd_mul (pow_dvd_pow (p:ℤ) (by decide)) (ih k (by omega) hh)

theorem deep {i : ℕ} (hi : 2 ≤ i) (h : (p:ℤ)^i ∣ (x:ℤ)-y) :
    (p:ℤ)^(i+3) ∣ pack C (a+2) x-pack C (a+2) y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm 2] at h ⊢
  obtain ⟨q,d⟩ := suffix h
  rw [pull C a q,show k+2+3=5+k by omega,pow_add]
  exact mul_dvd_mul_left _ (shared C d)

theorem adjacent (hx : x < p^(a+2)) (hy : y < p^(a+2)) (ne : x ≠ y)
    (xy : x%(p^2) = y%(p^2)) (xz : x%(p^2) ≠ z%(p^2)) :
    ¬Flat ((p:ℤ)^(a+2)) ((p:ℤ)^need (a+2)) (pt C (a+2) x) (pt C (a+2) y) (pt C (a+2) z) := by
  rintro ⟨X,Y,Z,W,hX,hY,hZ,hW,e⟩
  let d := Cube.factor p (digit p x) (digit p z)
  have div : d ∣ (p:ℤ)^2 := by unfold d Cube.factor; split; exact dvd_pow_self _ (by decide); exact one_dvd _
  have two : (p:ℤ)^2 ∣ (p:ℤ)^(a+2) := pow_dvd_pow (p:ℤ) (show 2 ≤ a+2 by omega)
  have hz : d ∣ Z := by
    apply ((hZ.of_dvd two).trans ((first_x C _ z).sub (first_x C _ x))).of_dvd div |>.dvd_iff.mpr
    unfold d Cube.factor
    split
    next he => exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr
      (show (digit p x).val ≡ (digit p z).val [MOD p] from he))
    · exact one_dvd _
  have dw : (p:ℤ)^3*d ∣ (p:ℤ)^4 := by
    unfold d Cube.factor; split
    · rw [← pow_succ]
    · rw [mul_one]; exact pow_dvd_pow _ (by decide)
  have nw : ¬(p:ℤ)^3*d ∣ W := by
    have four : (p:ℤ)^4 ∣ (p:ℤ)^need (a+2) :=
      pow_dvd_pow (p:ℤ) (show 4 ≤ need (a+2) by unfold need; omega)
    have h := (hW.of_dvd four).trans ((first_y C a z).sub (first_y C a x))
    exact fun w => (C.pairs (digit p x) (digit p z) (fun q => xz (congrArg Fin.val q))).2
      ((h.of_dvd dw).dvd_iff.mp w)
  have all (i : ℕ) (hi : 2 ≤ i) (hia : i ≤ a+2) : (p:ℤ)^i ∣ X := by
    induction i, hi using Nat.le_induction with
    | base =>
      exact (hX.of_dvd two).dvd_iff.mpr (mod_nat.mpr (show x ≡ y [MOD p^2] from xy))
    | succ i hi ih =>
      have dx := ih (by omega)
      have bound : i+3 ≤ need (a+2) := by unfold need; omega
      have dy : (p:ℤ)^(i+3) ∣ Y :=
        (hY.of_dvd (pow_dvd_pow _ bound)).dvd_iff.mpr
          (deep C hi ((hX.of_dvd (pow_dvd_pow _ (by omega : i ≤ a+2))).dvd_iff.mp dx))
      have prod : (p:ℤ)^i * ((p:ℤ)^3*d) ∣ X*W := by
        rw [e,← mul_assoc]
        rw [pow_add] at dy
        exact mul_dvd_mul dy hz
      obtain ⟨q,hq⟩ := dx
      rw [hq,mul_assoc ((p:ℤ)^i) q] at prod
      have u := Int.dvd_of_mul_dvd_mul_left (pow_ne_zero i (nz p)) prod
      have dq : (p:ℤ) ∣ q := by
        have pr := Nat.prime_iff_prime_int.mp (Tree.prime p)
        by_contra hn
        apply nw
        unfold d Cube.factor at u ⊢
        split at u <;> simp only [*,↓reduceIte]
        · exact pr.pow_dvd_of_dvd_mul_left 4 hn u
        · rw [mul_one] at u ⊢
          exact pr.pow_dvd_of_dvd_mul_left 3 hn u
      rw [hq,pow_succ]
      exact mul_dvd_mul_left _ dq
  exact ne ((mod_nat.mp (hX.dvd_iff.mp (all _ (by omega) le_rfl))).eq_of_lt_of_lt hx hy)

end Torus.Short
