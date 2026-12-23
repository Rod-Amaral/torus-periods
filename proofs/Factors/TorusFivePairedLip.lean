import TorusFivePairedGraphs

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime]
section
variable {x y z : ℤ}

abbrev Agree (k : ℕ) (x y : ℤ) := x ≡ y [ZMOD (2:ℤ)^k]

theorem down (h : Agree k x y) (le : l≤k) : Agree l x y :=
  h.of_dvd (pow_dvd_pow _ le)

theorem flip (h : Agree k x y) (ne : ¬Agree (k+1) x y) :
    Agree (k+1) y (x+2^k) := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp h
  have n : ¬2∣u := by
    intro e
    apply ne
    rw [Agree,Int.modEq_iff_dvd,hu,pow_succ]
    exact mul_dvd_mul (dvd_refl _) e
  have v : 2∣1-u := by omega
  rw [Agree,Int.modEq_iff_dvd,show x+2^k-y=2^k*(1-u) by linear_combination -hu,pow_succ]
  exact mul_dvd_mul (dvd_refl _) v

theorem solve_long (le : k<a+1) {u v : ℤ} (h : Agree k u v)
    (ne : ¬Agree (k+1) u v) (d : Agree k x y) :
    ∃ t : ℤ, Agree (a+1) (x-t*u) (y-t*v) := by
  have gcd := gcd_at Nat.prime_two (show k<a+1 by omega)
    (Int.modEq_iff_dvd.mp h) (mt Int.modEq_iff_dvd.mpr ne)
  have dvd : (↑((v-u).gcd (W a)) : ℤ) ∣ y-x := by
    rw [gcd,Nat.cast_pow]
    exact Int.modEq_iff_dvd.mp d
  obtain ⟨r,e⟩ := dvd
  refine ⟨(v-u).gcdA (W a) * r,?_⟩
  apply Int.modEq_iff_dvd.mpr
  rw [Int.gcd_eq_gcd_ab] at e
  refine ⟨(v-u).gcdB (W a)*r,?_⟩
  simp only [W,Nat.cast_pow,Nat.cast_ofNat] at *
  linear_combination e

end

variable (B : Board a p)

def Board.x (i : Idx a p) : ℤ := (B.f i).1
def Board.y (i : Idx a p) : ℤ := (B.f i).2

omit [Fact p.Prime] in
theorem Board.col_eq (t : ℤ) (i j : Idx a p) :
    B.col t i=B.col t j ↔ Agree (a+1) (B.x i-t*B.y i) (B.x j-t*B.y j) := by
  simp only [Agree,Board.col,ZMod.intCast_eq_intCast_iff,W,Nat.cast_pow,Nat.cast_ofNat,Board.x,Board.y]

theorem Board.lip (odd : 2<p) {i j : Idx a p} (x : B.X i=B.X j) (y : B.Y i=B.Y j)
    (lt : k<a+1) (h : Agree k (B.x i) (B.x j)) : Agree (k+1) (B.y i) (B.y j) := by
  induction k with
  | zero =>
    by_contra n
    obtain ⟨t,e⟩ := solve_long lt (u:=B.y i) (v:=B.y j) (by simpa only [Agree,pow_zero] using (Int.modEq_one : B.y i ≡ B.y j [ZMOD 1])) n h
    exact B.separate odd (by rintro rfl;exact n (by rfl)) x y t ((B.col_eq t _ _).mpr e)
  | succ k ih =>
    by_contra n
    obtain ⟨t,e⟩ := solve_long lt (ih (by omega) (down h (by omega))) n h
    exact B.separate odd (by rintro rfl;exact n (by rfl)) x y t ((B.col_eq t _ _).mpr e)

#print axioms Board.lip
end Torus.Paired
