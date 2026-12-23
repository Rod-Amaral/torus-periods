import TorusFiveDensityPeriod
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
theorem loose_hits (hp:p.Prime) (hq:q.Prime) (N:ℕ) :
    N*(∑ m∈upto N,hit p m*hit q m)≤(N/p+1)*(N/q+1)+(if p=q then N*(N/p) else 0) := by
  by_cases e:p=q
  · subst q
    have eq (m:ℕ) : hit p m * hit p m = if p∣m then 1 else 0 := by unfold hit;split <;> simp
    simp only [eq,←card_filter,hits,↓reduceIte]
    exact Nat.le_add_left _ _
  have g : ∀ m:ℕ,p∣m ∧ q∣m ↔ p*q∣m := by
    intro m
    exact ⟨fun h => ((Nat.coprime_primes hp hq).mpr e).mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩⟩
  have count : (∑ m∈upto N,hit p m*hit q m) = N/(p*q) := by
    rw [←hits,card_filter]
    apply sum_congr rfl
    intro m _
    simp only [hit,←g]
    by_cases u:p∣m <;> by_cases v:q∣m <;> simp [u,v]
  rw [count,ite_eq_right e,add_zero]

  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp.pos hq.pos)
  rw [mul_left_comm,mul_mul_mul_comm p q (N/p+1) (N/q+1)]
  have lo (d:ℕ) (pd:0<d) : N≤d*(N/d+1) := by
    rw [mul_comm,Nat.succ_mul]
    exact (Nat.lt_div_mul_add pd).le
  exact (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)).trans (Nat.mul_le_mul (lo p hp.pos) (lo q hq.pos))

theorem second_raw (pr:∀ p∈S,p.Prime) (N:ℕ) :
    N*(∑ m∈upto N,score S m^2)≤(mass S N+S.card)^2+N*mass S N := by
  have v (m:ℕ) : score S m^2 = ∑ p∈S,∑ q∈S,hit p m*hit q m := by
    rw [sq,show score S m=∑ p∈S,hit p m by rw [score,card_filter];rfl,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  simp_rw [v]
  rw [sum_comm,mul_sum]
  have z (p:ℕ) (hp:p∈S) :
      N*(∑ m∈upto N,∑ q∈S,hit p m*hit q m) ≤ (N/p+1)*(mass S N+S.card) + N*(N/p) := by
    rw [sum_comm,mul_sum]
    have w := sum_le_sum (s:=S) (fun q hq => loose_hits (pr p hp) (pr q hq) N)
    rw [sum_add_distrib,←mul_sum (a:=N/p+1),sum_add_distrib,sum_ite_eq,ite_eq_left hp] at w
    simpa [mass] using w
  have w := sum_le_sum z
  rw [sum_add_distrib,←sum_mul,←mul_sum,←mul_sum,sum_add_distrib] at w
  rw [sq (mass S N+S.card),←mul_sum]
  simpa [mass] using w

theorem second_all (pr:∀ p∈S,p.Prime) (sub:S⊆upto N) :
    N*(∑ m∈upto N,score S m^2)≤mass S N^2+4*N*mass S N := by
  have l := card_le_card sub
  rw [size_upto] at l
  have low : S.card ≤ mass S N := by
    calc
      _ = ∑ _p∈S,1 := by simp
      _ ≤ _ := sum_le_sum fun p h => Nat.div_pos (mem_upto.mp (sub h)).2 (pr p h).pos
  apply (second_raw pr N).trans
  nlinarith only [Nat.mul_le_mul_right (mass S N) l,Nat.mul_le_mul l low]

#print axioms second_all
end Torus.Distribution
