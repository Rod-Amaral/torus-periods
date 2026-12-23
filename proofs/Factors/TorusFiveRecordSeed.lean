import TorusFiveFirstGap
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
variable {k a u x b:ℕ}

theorem binom_lower (hn:4≤n) : 2^n<n.centralBinom := by
  have v := Nat.four_pow_lt_mul_centralBinom n hn
  rw [show 4=2*2 by decide,mul_pow] at v
  exact Nat.lt_of_mul_lt_mul_left (v.trans_le (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le))

theorem factor_small (hn:0<n) (p:ℕ) : p^(n.centralBinom.factorization p)≤2*n := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  by_cases hp : p.Prime
  · exact (Nat.pow_le_pow_right hp.pos Nat.factorization_choose_le_log).trans
      (Nat.pow_log_le_self p (by positivity))
  rw [Nat.factorization_eq_zero_of_not_prime _ hp,pow_zero]
  omega

theorem many_factors (hk:2≤k) :
    k ≤ (2*k^2).centralBinom.primeFactors.card := by
  let n := 2*k^2
  have hn : 4≤n := by unfold n;nlinarith
  have h : 2*k≤2^k := by
    clear hn n
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ];omega
  have le : 2*n ≤ 2^(2*k) := by
    rw [mul_comm 2 k,pow_mul]
    exact le_trans (by unfold n;nlinarith : 2*n ≤ (2*k)^2) (Nat.pow_le_pow_left h _)
  have f : n.centralBinom ≤ (2^(2*k))^n.centralBinom.primeFactors.card := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_pos n).ne']
    rw [←prod_const]
    apply prod_le_prod
    intro p _
    exact (factor_small (by omega:0<n) p).trans le
  have g := (binom_lower hn).trans_le f
  rw [←pow_mul] at g
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp g
  conv_lhs at hlt => rw [show n=2*k*k by unfold n;ring]
  exact (Nat.lt_of_mul_lt_mul_left hlt).le

theorem seed (hk:2≤k) :
    ∃ m:ℕ,0<m ∧ m≤(4*k^2)^k ∧ k≤m.primeFactors.card := by
  let n := 2*k^2
  have hn : 0<n := by unfold n;positivity
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq (many_factors hk)
  let m := ∏ p∈S,p
  have pr : ∀ p∈S,p.Prime := fun _ h => (Nat.mem_primeFactors.mp (sub h)).1
  have hm : 0<m := prod_pos fun p h => (pr p h).pos
  refine ⟨m,hm,?_,?_⟩
  · conv_rhs => arg 2; rw [←card]
    rw [←prod_const]
    apply prod_le_prod
    intro p h
    obtain ⟨hp,d,z⟩ := Nat.mem_primeFactors.mp (sub h)
    have v := Nat.pow_le_pow_right hp.pos (hp.factorization_pos_of_dvd z d)
    rw [pow_one] at v
    exact v.trans ((factor_small hn p).trans (by unfold n;omega))
  have sub' : S⊆m.primeFactors := fun p h =>
    Nat.mem_primeFactors.mpr ⟨pr p h,dvd_prod_of_mem (fun x:ℕ => x) h,hm.ne'⟩
  exact card ▸ card_le_card sub'

#print axioms seed
end Torus.Distribution
