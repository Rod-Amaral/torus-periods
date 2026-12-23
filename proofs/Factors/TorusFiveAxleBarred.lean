import TorusFiveAxleSource
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

def barred (i l R:ZMod 2) (z:ℕ→ℤ) (x:ℕ) : ℤ :=
  ((z (put i (put R 0))-z (put l x))/2)*((put i (put R 0):ℤ)-put l x)

theorem odd_product {a b:ℤ} (ha:¬2∣a) (hb:¬2∣b) : ¬2∣a*b :=
  fun h => ((Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_or_dvd h).elim ha hb

theorem modfour_product {a b c d:ℤ} (hb:¬2∣b) (e:b≡d [ZMOD 4]) :
    4∣a*b-c*d ↔ 4∣a-c := by
  have q: (4:ℤ)∣c*d-c*b := Int.modEq_iff_dvd.mp (e.mul_left c)
  have f:b≡1 [ZMOD 4] ∨ b≡-1 [ZMOD 4] := by simp only [Int.modEq_iff_dvd];omega
  have g : 4∣a*b-c*b ↔ 4∣a-c := by
    rw [←sub_mul]
    rcases f with w|w
    · simpa only [mul_one] using (w.mul_left (a-c)).dvd_iff
    simpa only [mul_neg_one,dvd_neg] using (w.mul_left (a-c)).dvd_iff
  omega

variable {R S:ZMod 2} (h:Origin a n z f A i l R S)
include h

theorem Origin.odd (hx:x<2^(a+2)) : ¬(2:ℤ)∣barred i l R z x := by
  obtain ⟨e,g⟩ := h.gap hx (by positivity)
  norm_num at e g
  exact odd_product (by omega) (odd_diff h.li x (put R 0))

theorem Origin.pair (hx:x<2^(a+2)) (hy:y<2^(a+2)) (eq:(2:ℤ)∣(y:ℤ)-x) :
    (4:ℤ)∣barred i l R z y-barred i l R z x ↔ (4:ℤ)∣child z l y-child z l x := by
  have q := dx l x y
  have g := dy h.ok.lip l x y
  norm_num at q g
  have e := (h.gap hx (by positivity)).1
  have f' := (h.gap hy (by positivity)).1
  norm_num at e f'
  rw [barred,barred,modfour_product (odd_diff h.li y (put R 0)) (by rw [Int.modEq_iff_dvd];omega)]
  omega

#print axioms Origin.odd
#print axioms Origin.pair
end Torus.Pencil
