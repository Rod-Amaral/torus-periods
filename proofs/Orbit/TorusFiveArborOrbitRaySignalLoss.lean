import TorusFiveArborOrbitRaySignalCriterion
namespace Torus.Indicator
open Finset
variable {a b d m n k p q t j r l h s u v T:ℕ}


noncomputable def rad (m:ℕ):ℕ:=∏p∈m.primeFactors,p

theorem rad_dvd {x:ℕ} (H:∀q∈m.primeFactors,q∣x):rad m∣x:=by
  by_cases X:x=0
  · rw [X];exact dvd_zero _
  have S:m.primeFactors⊆x.primeFactors:=fun q F=>
    Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp F).1,H q F,X⟩
  exact (prod_dvd_prod_of_subset _ _ (fun n=>n) S).trans (Nat.prod_primeFactors_dvd x)

theorem rad_pos (hm:1<m):0<rad m:=
  Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) (by omega)

theorem rad_prime (F:q∈m.primeFactors):q∣rad m:=dvd_prod_of_mem (fun n=>n) F

theorem pass_mul (hm:1<m) (P:Pass m u T) (E:d∈exceptions m u):d*rad m∣T:=by
  obtain ⟨q,Q⟩:=some_prime hm
  obtain ⟨x,X⟩:=(dvd_mul_right ..).trans (P _ E q Q)
  have D:=mem_exceptions.mp E
  have J:=Nat.pos_of_dvd_of_pos D.1 (Nat.pos_of_ne_zero D.2.1)
  rw [X,Nat.mul_dvd_mul_iff_left J]
  apply rad_dvd
  intro p F
  apply (Nat.mul_dvd_mul_iff_left J).mp
  rw [←X]
  exact P _ E p F

noncomputable def loss (m u:ℕ):ℕ:=(exceptions m u).lcm id

theorem pass_divides (hm:1<m) (V:0<u):Pass m u T ↔ rad m*loss m u ∣ T:=by
  constructor
  · intro P
    have B:1∈exceptions m u:=mem_exceptions.mpr ⟨one_dvd u,V.ne',missing_one m⟩
    have J:=pass_mul hm P B
    rw [one_mul] at J
    obtain ⟨w,W⟩:=J
    rw [W,Nat.mul_dvd_mul_iff_left (rad_pos hm)]
    apply Finset.lcm_dvd_iff.mpr
    intro n E
    apply (Nat.mul_dvd_mul_iff_left (rad_pos hm)).mp
    rw [←W,mul_comm]
    exact pass_mul hm P E
  intro G d E q Q
  have Z:d∣loss m u:=dvd_lcm (f:=id) E
  rw [mul_comm]
  exact (Nat.mul_dvd_mul (rad_prime Q) Z).trans G

theorem loss_formula (hm:1<m) (H:IsPeriod m u) (S:Supported m u):
    exactFormula m=rad m*loss m u:=by
  have A:=(formula_period _ hm).1.1
  have D:=(pass_divides hm H.1).mp (pass hm A S)
  have F:=(pass_iff hm H S).mpr
    ⟨Nat.pos_of_dvd_of_pos D A.1,(pass_divides hm H.1).mpr (dvd_refl _)⟩
  exact Nat.dvd_antisymm ((period_iff_formula_dvd hm).mp F).2 D

theorem radix (hm:1<m):
    exactFormula m=(∏q∈m.primeFactors,q)*(exceptions m (period m)).lcm id:=
  loss_formula hm (working_period hm) (supported_period m)

end Torus.Indicator
