import TorusShear

/-! A mixed difference of the shear counts detects points with the same vertical
residue. The proof uses only divisibility, with no field or character sums. -/
namespace Torus.Shear
open Finset
variable {m n : ℕ} {u v : ℤ}

def Covers (m : ℕ) (u v : ℤ) : Prop :=
  ∀ g : ℕ, g ∣ m → g ≠ m → (g:ℤ) ∣ u ∨ (g:ℤ) ∣ v

def atPoint (m : ℕ) (x y : ℤ) : ℕ := if (m:ℤ) ∣ x ∧ (m:ℤ) ∣ y then 1 else 0

def count (m : ℕ) (f : Fin (2*m) → Point) (a b : ℤ) :=
  ∑ i, atPoint m ((f i).1-a) ((f i).2-b)

theorem shift_hits (hm : 0 < m) (x y u : ℤ)
    (hu : (↑(y.gcd m):ℤ) ∣ u) : hits m (x-u) y = hits m x y := by
  have eq : (↑(y.gcd m):ℤ) ∣ x-u ↔ (↑(y.gcd m):ℤ) ∣ x := by
    constructor
    · intro h
      simpa using dvd_add h hu
    exact fun h => dvd_sub h hu
  simp only [hits_eq hm,eq]

theorem mixed_hits (hm : 0 < m) (h : Covers m u v) (x y : ℤ) :
    (hits m x y + hits m (x-u-v) y) + m * (atPoint m (x-u) y + atPoint m (x-v) y) =
    (hits m (x-u) y + hits m (x-v) y) + m * (atPoint m x y + atPoint m (x-u-v) y) := by
  by_cases hy : (m:ℤ) ∣ y
  · have eq : y.gcd m = m :=
      Nat.dvd_antisymm (Int.ofNat_dvd.mp (Int.gcd_dvd_right _ _)) (Int.dvd_gcd hy dvd_rfl)
    have one (w) : hits m w y = m*atPoint m w y := by
      rw [hits_eq hm,eq]
      simp only [atPoint,hy,and_true]
      split <;> simp
    rw [one,one,one,one]
    ring
  have ne : y.gcd m ≠ m := fun e => hy (e ▸ (Int.gcd_dvd_left y (m:ℤ)))
  have none (w) : atPoint m w y = 0 := by simp [atPoint,hy]
  simp only [none,add_zero,mul_zero]
  rcases h _ (Int.ofNat_dvd.mp (Int.gcd_dvd_right _ _)) ne with a|b
  · rw [sub_right_comm x u v,shift_hits hm (x-v) y u a,shift_hits hm x y u a]
  rw [shift_hits hm (x-u) y v b,shift_hits hm x y v b,add_comm]

theorem rectangle (hm : 0 < m) (h : Covers m u v)
    (f : Fin (2*m) → Point) (cap : Cap m n f) (a b : ℤ) :
    count m f a b + count m f (a+u+v) b =
      count m f (a+u) b + count m f (a+v) b := by
  let hit (x : ℤ) (i : Fin (2*m)) := hits m ((f i).1-x) ((f i).2-b)
  let pt (x : ℤ) (i : Fin (2*m)) := atPoint m ((f i).1-x) ((f i).2-b)
  have one (i) (_ : i ∈ (univ : Finset (Fin (2*m)))) :
      (hit a i + hit (a+u+v) i) + m * (pt (a+u) i + pt (a+v) i) =
      (hit (a+u) i + hit (a+v) i) + m * (pt a i + pt (a+u+v) i) := by
    simpa only [hit,pt,sub_add_eq_sub_sub] using mixed_hits hm h ((f i).1-a) ((f i).2-b)
  have e := sum_congr rfl one
  have mass' (x) : ∑ i, hit x i = 2*m := mass hm f cap b x
  have count' (x) : ∑ i, pt x i = count m f x b := rfl
  simp only [sum_add_distrib,← mul_sum,mass',count'] at e
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e.symm)

#print axioms rectangle
end Torus.Shear
