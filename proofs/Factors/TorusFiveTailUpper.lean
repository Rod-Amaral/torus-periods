import TorusFiveTailMoment
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
variable {k a u x b:ℕ}

open scoped Classical
noncomputable def rareSet (N k:ℕ) :=
  (upto N).filter (fun m => 1<m ∧ m^(k+2)<exactFormula m)

theorem tail_upper (le:N≤scaleTop t) (k:ℕ) :
    k.factorial*(rareSet N k).card≤rate t^k*N := by
  let S:=primesUp N
  have large (m:ℕ) (h:m∈rareSet N k) : k≤score S m := by
    obtain ⟨mem,hi,v⟩ := mem_filter.mp h
    have big := (Nat.pow_lt_pow_iff_right hi).mp (v.trans_le (period_cap hi))
    have sub : m.primeFactors⊆S.filter (fun p => p∣m) := by
      intro q hq
      obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hq
      exact mem_filter.mpr ⟨up_iff.mpr ⟨pr,(Nat.le_of_dvd (by omega) d).trans (mem_upto.mp mem).2⟩,d⟩
    exact (by omega:k≤m.primeFactors.card).trans (card_le_card sub)
  have lim : ∀ p∈S,p.Prime ∧ p≤scaleTop t :=
    fun _ h => ⟨(up_iff.mp h).1,(up_iff.mp h).2.trans le⟩
  apply le_trans _ (moments lim N k)
  apply le_trans _ (sum_le_sum_of_subset (show rareSet N k⊆upto N from filter_subset _ _))
  rw [mul_comm,←smul_eq_mul,←sum_const,←Nat.descFactorial_self]
  exact sum_le_sum fun m h => Nat.descFactorial_le _ (large m h)

theorem tail_powers (le:N≤scaleTop t) (big:(rate t)^2*b≤k+1) :
    b^k*(rareSet N (2*k)).card ≤ N := by
  have h := tail_upper le (2*k)
  have pd : 0<rate t := by unfold rate;omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pd (n:=2*k))
  rw [←mul_assoc]
  apply le_trans _ h
  apply Nat.mul_le_mul_right
  rw [pow_mul,←mul_pow,two_mul]
  exact (Nat.pow_le_pow_left big _).trans ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans
    Nat.factorial_mul_pow_le_factorial)

#print axioms tail_upper
#print axioms tail_powers
end Torus.Distribution
