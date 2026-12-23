import TorusFiveArborOrbitRayPrismCross
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]

open Torus.High Ridge Ridge.Palette
variable {K N M y x h g:ℕ}

variable {e z u v k f:ℕ}

omit [Fact q.Prime] in
theorem window_sizes (W:Window q d K M)
    (H:d*(cadence q e*N)≤K):
    N≤(q*M-K)/cadence q e ∧ K≤d*(cadence q e*((q*M-K)/cadence q e+1)) ∧
    2*(8*(q-1)*((q*M-K)/cadence q e))≤M ∧ M≤K:=by
  have P:=W.big
  have Q:=W.level
  obtain ⟨C,E,R⟩:=cadence_size e (by omega:2<q)
  have U:=W.lower
  have B:=W.close.2
  have G:=W.close.1
  have S:=Nat.mul_le_mul_right M P
  have T:2048*(q*M-K)≤M:=by
    apply Nat.le_of_mul_le_mul_left _ (show 0<q by omega)
    rw [mul_left_comm q 2048,←mul_assoc]
    have :=W.gap
    omega
  refine ⟨?_,?_,?_,by omega⟩
  · rw [Nat.le_div_iff_mul_le E,mul_comm]
    exact Nat.le_of_mul_le_mul_left (H.trans U) (by omega)
  · apply U.trans
    apply Nat.mul_le_mul_left
    rw [mul_comm (cadence q e)]
    exact (Nat.div_lt_iff_lt_mul E).mp (Nat.lt_succ_self _) |>.le
  have A:=(Nat.mul_le_mul_right ((q*M-K)/cadence q e) C).trans (Nat.mul_div_le _ _)
  omega

end Torus.Duplex.Reflection
