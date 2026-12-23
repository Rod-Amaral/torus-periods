import TorusFiveGridCert
import TorusFiveTwelveCaps

namespace Torus.TwentyFour
open Torus.BinaryCases.Six

set_option maxHeartbeats 15000000 in
theorem cap576 : HasCap 24 576 48 :=
  GridCert.cert (T:=#[(0,72),(9,126),(18,264),(3,174),(12,120),(21,270),
      (6,312),(15,318),(16,36),(1,564),(10,156),(19,540),
      (4,204),(13,396),(22,180),(7,516),(8,534),(17,360),
      (2,486),(11,552),(20,390),(5,120),(14,342),(23,312),
      (0,73),(9,127),(18,265),(3,175),(12,121),(21,271),
      (6,313),(15,319),(16,37),(1,565),(10,157),(19,541),
      (4,205),(13,397),(22,181),(7,517),(8,535),(17,361),
      (2,487),(11,553),(20,391),(5,121),(14,343),(23,313)]) (by decide +kernel)

theorem base8 : tau 8 32 = 16 := by
  have h := power_full_iff (b:=5) Nat.prime_two (show 0 < 3 by decide)
  rw [formula_binary 3 (by decide),Nat.factorization_pow_self Nat.prime_two] at h
  exact h.mpr (by decide)

theorem amp2 : Amplifies 3 2 3 6 := by
  intro s hs
  rw [period3] at hs
  have div : s ∣ 3^2 := (Nat.mem_divisors.mp hs).1
  obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp div
  subst s
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact Transfer.product 3 1 3 5 1 (by decide) (by decide) (by decide) (by decide)
      (by rw [one_column (by decide : 0 < 3)];decide) base8
  · exact Transfer.product 3 3 3 5 1 (by decide) (by decide) (by decide) (by decide)
      (by rw [plane 3 (by decide) (by decide)];decide) base8
  change tau 24 576 = 8*tau 3 9
  rw [base3]
  exact le_antisymm (tau_bound _ _) (le_tau (by decide) cap576)

theorem amp3 : Amplifies 8 3 1 4 := by
  apply transfer_amplifies (b:=2) (k:=2) (by decide) (by decide) (by decide) (by decide)
    (by decide) base3

#print axioms cap576
#print axioms amp2
#print axioms amp3
end Torus.TwentyFour
