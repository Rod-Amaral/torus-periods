import TorusFiveBinaryCompress

/-! Reduction of two simultaneous prime-exponent gains to one binary transversal problem. -/
namespace Torus.BinaryThree
open BinaryCases.Six
variable {n L : ℕ}

theorem obstruction_period (hn : 0<n) (no : ¬Transversal n) (per : SetPeriod (M n*3) L) :
    2^(2*(n+1))*27 ∣ L := by
  have large : 1 < M n := Nat.one_lt_pow (Nat.succ_ne_zero n) (by decide)
  have hm : 1 < M n*3 := by omega
  have h := (setPeriod_iff hm).mp per
  have pos : 0 < M n := by omega
  have upper : tau (M n*3) (N n*9) ≠ 2*(M n*3) := by
    intro e
    have hc := tau_spec (show 0<M n*3 by omega) (show 0<N n*9 by unfold N;positivity)
    rw [e] at hc
    exact no (obstruction hn hc)
  have tb : exactFormula (M n) = N n := by
    rw [M,N,formula_binary (n+1) (by omega),show 2*(n+1)-1=n+1+n by omega]
  have two : 2^(2*(n+1)) ∣ L := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization h.1.ne').mpr
    by_contra! e
    have a := amplifies_of_period (r:=3) (p:=2) (a:=n+1) (b:=n+1+n)
      Nat.prime_two (by decide) (by omega) (by decide)
      (by rw [mul_comm];exact hm) (by rw [mul_comm];exact h : IsPeriod _ L) (by omega)
    have g := a 9 (by rw [period3];exact Nat.mem_divisors.mpr ⟨dvd_refl _,by decide⟩)
    rw [base3,mul_comm 3,mul_comm 9] at g
    apply upper
    rw [M,N,g];ring
  have three : 3^3 ∣ L := by
    apply ((show Nat.Prime 3 by decide).pow_dvd_iff_le_factorization h.1.ne').mpr
    by_contra! e
    have a := amplifies_of_period (r:=M n) (p:=3) (a:=1) (b:=2)
      (by decide) pos Nat.one_pos ((show Nat.Coprime 2 3 by decide).pow_left _)
      (by rw [pow_one];exact hm) (by rw [pow_one];exact h : IsPeriod _ L) (by omega)
    have hd : N n ∣ period (M n) := by
      rw [← tb]
      exact (formula_period _ large).2 _ ⟨period_pos _,fun z hz => periodic _ z large hz⟩
    have g := a (N n) (Nat.mem_divisors.mpr ⟨hd,(period_pos _).ne'⟩)
    have b : tau (M n) (N n)=2*M n := by
      apply (power_full_iff (a:=n+1) (b:=n+1+n) Nat.prime_two (by omega)).mpr
      rw [← show M n=2^(n+1) from rfl,tb,N,Nat.factorization_pow_self Nat.prime_two]
    rw [b,pow_one,show (3:ℕ)^2=9 by decide] at g
    apply upper
    rw [g];ring
  exact (((show Nat.Coprime 2 3 by decide).pow_left _).pow_right 3).mul_dvd_of_dvd_of_dvd two three

theorem lower48 (no : ¬Transversal 3) (per : SetPeriod 48 L) : 6912 ∣ L :=
  obstruction_period (n:=3) (by decide) no per

#print axioms obstruction_period
end Torus.BinaryThree
