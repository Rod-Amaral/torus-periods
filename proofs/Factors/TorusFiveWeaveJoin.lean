import TorusFiveWeavePad
namespace Torus.Pencil.Pad
open Torus.Digits Torus.Tree
variable {p a b k x y z : ℕ} [Fact p.Prime]
variable (C : Head p) (w : ℕ→ℤ)
variable (lip : Lip p w)
include lip

theorem packed : Lip p (pack C w) := by
  intro i x y d
  match i with
  | 0 => simp
  | 1 => rw [pow_one] at d ⊢; exact shared1 C w d
  | i+2 =>
    obtain ⟨eq,h⟩ := Cube.suffix d
    rw [pull C w eq,pow_add,mul_comm ((p:ℤ)^i)]
    exact mul_dvd_mul (pow_dvd_pow _ (by decide)) (lip h)

theorem deep {i : ℕ} (hi : 2 ≤ i) (h : (p:ℤ)^i ∣ (x:ℤ)-y) :
    (p:ℤ)^(i+3) ∣ pack C w x-pack C w y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm 2] at h ⊢
  obtain ⟨q,d⟩ := Cube.suffix h
  rw [pull C w q,show k+2+3=5+k by omega,pow_add]
  exact mul_dvd_mul_left _ (lip d)

theorem adjacent (ab:a≤b+1) (hx : x < p^(a+2)) (hy : y < p^(a+2)) (ne : x ≠ y)
    (xy : x%(p^2) = y%(p^2)) (xz : x%(p^2) ≠ z%(p^2)) :
    ¬Flat ((p:ℤ)^(a+2)) ((p:ℤ)^(5+b)) (pt C w x) (pt C w y) (pt C w z) := by
  rintro ⟨X,Y,Z,W,hX,hY,hZ,hW,e⟩
  let d := Cube.factor p (digit p x) (digit p z)
  have div : d ∣ (p:ℤ)^2 := by unfold d Cube.factor; split; exact dvd_pow_self _ (by decide); exact one_dvd _
  have two : (p:ℤ)^2 ∣ (p:ℤ)^(a+2) := pow_dvd_pow (p:ℤ) (show 2 ≤ a+2 by omega)
  have hz : d ∣ Z := by
    apply ((hZ.of_dvd two).trans ((first_x C w z).sub (first_x C w x))).of_dvd div |>.dvd_iff.mpr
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
    have four : (p:ℤ)^4 ∣ (p:ℤ)^(5+b) :=
      pow_dvd_pow (p:ℤ) (show 4 ≤ (5+b) by omega)
    have h := (hW.of_dvd four).trans ((first_y C w z).sub (first_y C w x))
    exact fun w => (C.pairs (digit p x) (digit p z) (fun q => xz (congrArg Fin.val q))).2
      ((h.of_dvd dw).dvd_iff.mp w)
  have all (i : ℕ) (hi : 2 ≤ i) (hia : i ≤ a+2) : (p:ℤ)^i ∣ X := by
    induction i, hi using Nat.le_induction with
    | base =>
      exact (hX.of_dvd two).dvd_iff.mpr (mod_nat.mpr (show x ≡ y [MOD p^2] from xy))
    | succ i hi ih =>
      have dx := ih (by omega)
      have bound : i+3 ≤ (5+b) := by omega
      have dy : (p:ℤ)^(i+3) ∣ Y :=
        (hY.of_dvd (pow_dvd_pow _ bound)).dvd_iff.mpr
          (deep C w lip hi ((hX.of_dvd (pow_dvd_pow _ (by omega : i ≤ a+2))).dvd_iff.mp dx))
      have prod : (p:ℤ)^i * ((p:ℤ)^3*d) ∣ X*W := by
        rw [e,← mul_assoc]
        rw [pow_add] at dy
        exact mul_dvd_mul dy hz
      obtain ⟨q,hq⟩ := dx
      rw [hq,mul_assoc ((p:ℤ)^i) q] at prod
      have u := Int.dvd_of_mul_dvd_mul_left (pow_ne_zero i (Int.natCast_ne_zero.mpr (prime p).ne_zero)) prod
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


#print axioms adjacent
end Torus.Pencil.Pad
