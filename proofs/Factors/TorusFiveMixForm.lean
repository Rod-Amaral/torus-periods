import TorusFiveMixRepunit
import TorusFiveThreePrimes
namespace Torus.Mix
open Extension Finset
variable {q a p r s b k i c j u v:ℕ}

theorem repunit_form (hp:p.Prime) (big:41≤p) (edge:2*p+1=3^(k+1)) :
    ∃ b, Nat.clog 2 (p+1) ≤ b ∧ b ≤ Nat.clog 2 (3*(p+1)) ∧
      exactFormula (6*p) = p^2*(2^b*3^(k+2)) := by
  have two : 2 ∈ Nat.primeFactors 6 := by rw [six_factors];simp
  have both : 1 < 6*p := by omega
  have h := bounds (m:=6) (by decide) hp (by omega) two (six_range big 2 two)
  have f : 3 ∈ Nat.primeFactors (6*p) := Nat.mem_primeFactors.mpr
    ⟨by decide,dvd_mul_of_dvd_left (by decide) _,by omega⟩
  obtain ⟨per,least⟩ := formula_period _ both
  refine ⟨exponent (6*p) 2,?_,?_,?_⟩
  · rw [six_comp2] at h
    omega
  · rw [six_comp2,six_binary] at h
    have := Nat.clog_pos (by decide : 1<2) (show 1<3*(p+1) by omega)
    rw [show 6/2^1 = 3 by decide] at h
    omega
  rw [Extension.product (by decide) hp (by omega),six_factors,prod_pair (by decide),
    exponent_eq both per.1 least f,repunit hp big edge]

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem width6558 : exactFormula 6558 = 16052412598272 ∨ exactFormula 6558 = 32104825196544 := by
  obtain ⟨b,lo,hi,e⟩ := repunit_form (k:=6) (p:=1093) (by decide) (by decide) (by decide)
  rw [show Nat.clog 2 (1093+1)=11 by decide] at lo
  rw [show Nat.clog 2 (3*(1093+1))=12 by decide] at hi
  change exactFormula (6*1093) = _ ∨ exactFormula (6*1093) = _
  rw [e]
  interval_cases b <;> decide

#print axioms width6558
end Torus.Mix
