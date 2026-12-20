import TorusSevenBlock

/-! The finite table excludes collinearity for any lifts. -/
namespace Torus.Seven
open Digits

theorem product_lift {X Y u v d : ℤ} (hx : X ≡ u [ZMOD 49]) (hy : Y ≡ v [ZMOD 2401])
    (hd : d ∣ 2401) (hv : d ∣ v) (hu : 49*d ∣ 2401*u) :
    X*Y ≡ u*v [ZMOD 49*d] := by
  have dy := (hy.of_dvd hd).dvd_iff.mpr hv
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hy
  rw [Int.modEq_iff_dvd,show u*v-X*Y = (u-X)*Y+(v-Y)*u by ring, hk, mul_right_comm 2401]
  exact dvd_add (mul_dvd_mul (Int.modEq_iff_dvd.mp hx) dy) (dvd_mul_of_dvd_left hu _)

def point (a : Fin 49) : Point := (a.val,code a.val)

theorem ordered {a b c : Fin 49} (h : a < b) (h' : b < c) :
    ¬Flat 49 2401 (point a) (point b) (point c) := by
  obtain ⟨hb,hc,ib,ic,no⟩ := triples a b c h h'
  rintro ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩
  have hd : scale a b c ∣ 2401 := by
    exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  have f := product_lift hx hw hd hc ib
  have g := product_lift hz hy hd hb ic
  rw [e,mul_comm Y Z] at f
  exact no (Int.modEq_iff_dvd.mp (g.symm.trans f))

theorem distinct {a b c : Fin 49} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬Flat 49 2401 (point a) (point b) (point c) := by
  intro h
  rcases lt_or_gt_of_ne hab with ab|ba
  · rcases lt_or_gt_of_ne hbc with bc|cb
    · exact ordered ab bc h
    rcases lt_or_gt_of_ne hac with ac|ca
    · exact ordered ac cb h.swap
    exact ordered ca ab h.rotate.rotate
  · rcases lt_or_gt_of_ne hac with ac|ca
    · exact ordered ba ac h.rotate.swap
    rcases lt_or_gt_of_ne hbc with bc|cb
    · exact ordered bc ca h.rotate
    exact ordered cb ba h.rotate.rotate.swap

theorem low_block {a b : ℕ} (ha : 2 ≤ a) (hb : 4 ≤ b) {A B C : Point}
    {i j k : Fin 49} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ax : A.1 ≡ i.val [ZMOD 49]) (ay : A.2 ≡ code i [ZMOD 2401])
    (bx : B.1 ≡ j.val [ZMOD 49]) (by' : B.2 ≡ code j [ZMOD 2401])
    (cx : C.1 ≡ k.val [ZMOD 49]) (cy : C.2 ≡ code k [ZMOD 2401]) :
    ¬Flat (7^a) (7^b) A B C := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩
  have h1 : (49:ℤ) ∣ 7^a := pow_dvd_pow 7 ha
  have h2 : (2401:ℤ) ∣ 7^b := pow_dvd_pow 7 hb
  exact distinct ij ik jk ⟨X,Y,Z,W,(hx.of_dvd h1).trans (bx.sub ax),
    (hy.of_dvd h2).trans (by'.sub ay),(hz.of_dvd h1).trans (cx.sub ax),
    (hw.of_dvd h2).trans (cy.sub ay),e⟩

def need (a : ℕ) := 5*a/2 - 1

def pack : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, x => encode 7 1 x
  | a+2, x => code (x%49) + 7^5 * pack a (x/49)

def digit (x : ℕ) : Fin 49 := ⟨x%49,Nat.mod_lt _ (by decide)⟩
def pt (a x : ℕ) : Point := (x,pack a x)

variable {a x y z k : ℕ}

theorem first_x (a x : ℕ) : (pt a x).1 ≡ (digit x).val [ZMOD 49] := by
  exact (Int.natCast_modEq_iff.mpr (show x ≡ x%49 [MOD 49] from (Nat.mod_mod _ _).symm))

theorem first_y (a x : ℕ) : pack (a+2) x ≡ code (digit x) [ZMOD 2401] := by
  rw [pack]
  exact low_dvd (by decide : (2401:ℤ) ∣ 7^5)

theorem pull (a : ℕ) (h : x%49 = y%49) :
    pack (a+2) x - pack (a+2) y = 7^5*(pack a (x/49)-pack a (y/49)) := by
  rw [pack,pack,h,mul_sub,add_sub_add_left_eq_sub]

theorem shared1 (a : ℕ) (h : (7:ℤ) ∣ (x:ℤ)-y) :
    (7:ℤ) ∣ pack (a+2) x-pack (a+2) y := by
  have e : (digit y).val%7 = (digit x).val%7 := by
    have e' : y ≡ x [MOD 7] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h)
    simp only [digit,Nat.mod_mod_of_dvd _ (show 7 ∣ 49 by decide)]
    exact e'
  apply (((first_y a x).sub (first_y a y)).of_dvd (by decide : (7:ℤ) ∣ 2401)).dvd_iff.mpr
  by_cases eq : digit y = digit x
  · rw [eq]; simp
  have dy := (pairs _ _ eq).1
  rwa [factor,ite_eq_left e] at dy

theorem suffix (h : (7:ℤ)^(k+2) ∣ (x:ℤ)-y) :
    x%49 = y%49 ∧ (7:ℤ)^k ∣ (↑(x/49):ℤ)-↑(y/49) := by
  have q : x%49 = y%49 := ((mod_nat.mp h).symm.of_dvd
    (pow_dvd_pow _ (show 2 ≤ k+2 by omega) : 7^2 ∣ 7^(k+2)))
  rw [diff_digit q, pow_add, mul_comm ((7:ℤ)^k) _] at h
  exact ⟨q,Int.dvd_of_mul_dvd_mul_left (by decide : (49:ℤ) ≠ 0) h⟩

theorem shared (h : (7:ℤ)^k ∣ (x:ℤ)-y) : (7:ℤ)^k ∣ pack a x-pack a y := by
  induction k using Nat.strongRecOn generalizing a x y with
  | ind k ih =>
    match a with
    | 0 => simp [pack]
    | 1 =>
      rw [pack,pack]
      exact (pow_dvd_pow 7 (show k ≤ stride 7 * k by simp [stride]; omega)).trans
        (Digits.shared h)
    | a+2 =>
      match k with
      | 0 => simp
      | 1 => rw [pow_one] at h ⊢; exact shared1 a h
      | k+2 =>
        obtain ⟨q,hh⟩ := suffix h
        rw [pull a q,pow_add,mul_comm ((7:ℤ)^k)]
        exact mul_dvd_mul (pow_dvd_pow 7 (by decide)) (ih k (by omega) hh)

theorem deep {i : ℕ} (hi : 2 ≤ i) (h : (7:ℤ)^i ∣ (x:ℤ)-y) :
    (7:ℤ)^(i+3) ∣ pack (a+2) x-pack (a+2) y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm 2] at h ⊢
  obtain ⟨q,d⟩ := suffix h
  rw [pull a q,show k+2+3=5+k by omega,pow_add]
  exact mul_dvd_mul_left _ (shared d)

theorem adjacent (hx : x < 7^(a+2)) (hy : y < 7^(a+2)) (ne : x ≠ y)
    (xy : x%49 = y%49) (xz : x%49 ≠ z%49) :
    ¬Flat (7^(a+2)) (7^need (a+2)) (pt (a+2) x) (pt (a+2) y) (pt (a+2) z) := by
  rintro ⟨X,Y,Z,W,hX,hY,hZ,hW,e⟩
  let d := factor (digit x) (digit z)
  have div : d ∣ 49 := by unfold d factor; split <;> decide
  have two : (49:ℤ) ∣ 7^(a+2) := pow_dvd_pow 7 (show 2 ≤ a+2 by omega)
  have hz : d ∣ Z := by
    apply ((hZ.of_dvd two).trans ((first_x _ z).sub (first_x _ x))).of_dvd div |>.dvd_iff.mpr
    unfold d factor
    split
    next he => exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr
      (show (digit x).val ≡ (digit z).val [MOD 7] from he))
    · exact one_dvd _
  have dw : 343*d ∣ 2401 := by unfold d factor; split <;> decide
  have nw : ¬343*d ∣ W := by
    have four : (2401:ℤ) ∣ 7^need (a+2) :=
      pow_dvd_pow 7 (show 4 ≤ need (a+2) by unfold need; omega)
    have h := (hW.of_dvd four).trans ((first_y a z).sub (first_y a x))
    exact fun w => (pairs (digit x) (digit z) (fun q => xz (congrArg Fin.val q))).2
      ((h.of_dvd dw).dvd_iff.mp w)
  have all (i : ℕ) (hi : 2 ≤ i) (hia : i ≤ a+2) : (7:ℤ)^i ∣ X := by
    induction i, hi using Nat.le_induction with
    | base =>
      exact (hX.of_dvd two).dvd_iff.mpr (mod_nat.mpr (show x ≡ y [MOD 7^2] from xy))
    | succ i hi ih =>
      have dx := ih (by omega)
      have bound : i+3 ≤ need (a+2) := by unfold need; omega
      have dy : (7:ℤ)^(i+3) ∣ Y :=
        (hY.of_dvd (pow_dvd_pow _ bound)).dvd_iff.mpr
          (deep hi ((hX.of_dvd (pow_dvd_pow _ (by omega : i ≤ a+2))).dvd_iff.mp dx))
      have prod : (7:ℤ)^i * (343*d) ∣ X*W := by
        rw [e,← mul_assoc]
        rw [pow_add] at dy
        exact mul_dvd_mul dy hz
      obtain ⟨q,hq⟩ := dx
      rw [hq,mul_assoc ((7:ℤ)^i) q] at prod
      have u := Int.dvd_of_mul_dvd_mul_left (pow_ne_zero i (by decide : (7:ℤ) ≠ 0)) prod
      have dq : (7:ℤ) ∣ q := by
        have pr := Nat.prime_iff_prime_int.mp (show Nat.Prime 7 by decide)
        by_contra hn
        apply nw
        unfold d factor at u ⊢
        split at u <;> simp only [*,↓reduceIte] <;> first
          | exact pr.pow_dvd_of_dvd_mul_left 4 hn u
          | exact pr.pow_dvd_of_dvd_mul_left 3 hn u
      rw [hq,pow_succ]
      exact mul_dvd_mul_left _ dq
  exact ne ((mod_nat.mp (hX.dvd_iff.mp (all _ (by omega) le_rfl))).eq_of_lt_of_lt hx hy)

end Torus.Seven
