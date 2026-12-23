import TorusFivePackGap
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}

def piece (h b:ℕ) (u:ℤ) := (u/2^h)%2^b

variable {U V W:ℤ}

theorem piece_eq (hv:(2:ℤ)^h∣V-U) (b:ℕ) :
    V-U ≡ 2^h*(piece h b V-piece h b U) [ZMOD (2:ℤ)^(h+b)] := by
  have e : U%2^h=V%2^h := Int.modEq_iff_dvd.mpr hv
  have div : V-U=2^h*(V/2^h-U/2^h) := by
    linear_combination -e - Int.emod_add_mul_ediv V (2^h) + Int.emod_add_mul_ediv U (2^h)
  rw [div,pow_add]
  exact ((Int.mod_modEq _ _).sub (Int.mod_modEq _ _)).symm.mul_left'

theorem piece_dvd (hv:(2:ℤ)^h∣V-U) (le:d≤b) :
    (2:ℤ)^d∣piece h b V-piece h b U ↔ (2:ℤ)^(h+d)∣V-U := by
  rw [((piece_eq hv b).of_dvd (pow_dvd_pow _ (Nat.add_le_add_left le h))).dvd_iff,
    pow_add,Int.mul_dvd_mul_iff_left (by positivity)]

theorem piece_order (hv:(2:ℤ)^h∣V-U) (lt:d<b) (e:OrderAt (h+d) (V-U)) :
    OrderAt d (piece h b V-piece h b U) := by
  rw [OrderAt,piece_dvd hv lt.le,piece_dvd hv lt]
  exact e

theorem piece_same (hv:(2:ℤ)^(h+b)∣V-U) : piece h b V=piece h b U := by
  have hd := (piece_dvd ((pow_dvd_pow _ (Nat.le_add_right h b)).trans hv) le_rfl).mpr hv
  have em := Int.modEq_iff_dvd.mpr hd
  simpa only [piece,Int.emod_emod] using (show piece h b U%2^b=piece h b V%2^b from em).symm

theorem order_exists (u:ℤ) (ne:u≠0) : ∃ d:ℕ, OrderAt d u := by
  have some : ∃ d:ℕ, ¬(2:ℤ)^d∣u := by
    refine ⟨u.natAbs,fun e => ?_⟩
    have := Int.natAbs_le_of_dvd_ne_zero e ne
    rw [Int.natAbs_pow] at this
    exact (Nat.lt_two_pow_self (n:=u.natAbs)).not_ge this
  obtain ⟨d,w,l⟩ := Nat.find_spec some |> fun t =>
    (show ∃ d:ℕ, ¬(2:ℤ)^d∣u ∧ ∀ j<d, (2:ℤ)^j∣u from
      ⟨Nat.find some,t,fun j hj => Classical.byContradiction fun g => Nat.find_min some hj g⟩)
  cases d with
  | zero => simp at w
  | succ d => exact ⟨d,l d (by omega),w⟩

#print axioms piece_dvd
#print axioms order_exists
end Torus.Interleave
