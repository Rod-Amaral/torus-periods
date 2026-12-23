import TorusFiveArborDeltaSixFork
import TorusFiveArborPairTimes
import TorusFiveArborChainCost
namespace Torus.Pencil.Arbor.Depth.DeltaSix
open Torus.Tree Torus.Pencil.Fuse.Arbor
variable {a b k n q : ℕ} {z : ℕ → ℤ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem upper_mixed (H:exactFormula 729=14348907) (M:1<n) (E:n.factorization 3=6)
    (P:SetPeriod n k) : 27*n^2 ∣ 2*k := by
  have J:heightIndex 3 6=15:=by
    rcases candidates729 with B|B
    · have R : exactFormula 729=4782969:=by
        rw [show 729=(3:ℕ)^6 by decide,power_index (prime 3) (by decide:0<6),B]
        decide
      exact False.elim ((by decide:(14348907:ℕ)≠4782969) (H.symm.trans R))
    exact B
  have U:3^1∣n:=((prime 3).pow_dvd_iff_le_factorization (by omega:n≠0)).mpr (by omega)
  have D:3∈n.primeFactors:=Nat.mem_primeFactors.mpr ⟨prime 3,by simpa using U,by omega⟩
  have F₀:=full_component M ((setPeriod_iff M).mp P) D
  rw [E] at F₀
  have F₁:=(power_full_iff (prime 3) (by decide:0<6)).mp F₀
  change heightIndex 3 6 ≤ k.factorization 3 at F₁
  rw [J] at F₁
  have K:=period_square M P
  have Z:0<2*k:=Nat.mul_pos (by decide) ((setPeriod_iff M).mp P).1
  have W:=((prime 3).pow_dvd_iff_le_factorization Z.ne').mp
    (dvd_mul_of_dvd_right (((prime 3).pow_dvd_iff_le_factorization
      ((setPeriod_iff M).mp P).1.ne').mpr F₁) 2)
  have V:=Nat.div_pos (Nat.le_of_dvd Z K) (Nat.pow_pos (by omega:0<n))
  have L:3^3∣2*k/n^2:=by
    apply ((prime 3).pow_dvd_iff_le_factorization V.ne').mpr
    rw [Nat.factorization_div K,Finsupp.tsub_apply,Nat.factorization_pow,
        smul_apply,smul_eq_mul,E]
    omega
  rw [←Nat.div_mul_cancel K]
  exact Nat.mul_dvd_mul L dvd_rfl

end Torus.Pencil.Arbor.Depth.DeltaSix
