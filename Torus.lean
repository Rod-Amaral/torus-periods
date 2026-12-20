import TorusDigits
import TorusProduct
import TorusSets
import TorusSaturation

/-!
# An effective period for the toroidal no-three-in-line problem

`HasSet` quantifies over actual subsets of Fin m × Fin n. The auxiliary
quantity `tau` counts indexed configurations to handle the 1 by 1 base case.
`effective_period` gives the result for sets, with no auxiliary assumptions.
-/
namespace Torus

/-- Each prime power in the width contributes its full factor once
the height in this prime is large enough to label the base cap. -/
theorem factor (r s p a b D : ℕ) (hp : Nat.Prime p) (ha : 0 < a) (hr : 0 < r)
    (hs : 0 < s) (h : Nat.Coprime (r*s) p) (ht : tau r s ≤ p^D)
    (hb : D + cost p a ≤ b) :
    tau (r*p^a) (s*p^b) = p^a * tau r s :=
  product Digits.localCap r s p a b D hp ha hr hs h ht hb

theorem stabilize (r s p a b D : ℕ) (hp : Nat.Prime p) (ha : 0 < a) (hr : 0 < r)
    (hs : 0 < s) (h : Nat.Coprime (r*s) p) (ht : 2*r ≤ p^D)
    (hb : D + cost p a ≤ b) :
    tau (r*p^a) (s*p^b) = p^a * tau r s :=
  factor r s p a b D hp ha hr hs h ((tau_bound r s).trans ht) hb

theorem reduce_height (m n : ℕ) (hm : 1 < m) (hn : 0 < n) :
    tau m n = tau m (Nat.gcd n (period m)) :=
  tau_gcd_period stabilize strip m n (by omega) hn

theorem periodic (m n : ℕ) (hm : 1 < m) (hn : 0 < n) :
    tau m (n + period m) = tau m n :=
  tau_periodic stabilize strip m n (by omega) hn

theorem saturation (m n : ℕ) (hm : 1 < m) (hn : 0 < n) (hd : period m ∣ n) :
    IsGreatest {k | HasSet m n k} (2*m) := by
  rw [← tau_full_of_period_dvd stabilize m n (by omega) hn hd]
  exact tau_isGreatest hm hn

/-- The same maximum works at n, at the gcd, and at n plus the period.
The period itself also realizes the largest possible number of points. -/
theorem effective_period (m : ℕ) (hm : 1 < m) :
    0 < period m ∧
    IsGreatest {k | HasSet m (period m) k} (2*m) ∧
    ∀ n : ℕ, 0 < n → ∃ t : ℕ,
      IsGreatest {k | HasSet m n k} t ∧
      IsGreatest {k | HasSet m (Nat.gcd n (period m)) k} t ∧
      IsGreatest {k | HasSet m (n + period m) k} t := by
  refine ⟨period_pos m, saturation m _ hm (period_pos m) (dvd_refl _), ?_⟩
  intro n hn
  refine ⟨tau m n, tau_isGreatest hm hn, ?_, ?_⟩
  · rw [reduce_height m n hm hn]
    exact tau_isGreatest hm (Nat.gcd_pos_of_pos_left _ hn)
  · rw [← periodic m n hm hn]
    exact tau_isGreatest hm (Nat.add_pos_left hn _)

#print axioms factor
#print axioms effective_period
#print axioms saturation

end Torus
