import TorusFiveScaleRange
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem threshold_cap (mem:p∈m.primeFactors) :
    p^threshold m p≤m*(p^(m.factorization p))^2 := by
  obtain ⟨hp,dv,mz⟩ := Nat.mem_primeFactors.mp mem
  have ha := hp.factorization_pos_of_dvd mz dv
  have pos := Nat.ordCompl_pos p mz
  have g := Nat.pow_pred_clog_lt_self p (by omega:1<2*ordCompl[p] m)
  have e : threshold m p ≤ Nat.clog p (2*ordCompl[p] m)-1+(3*m.factorization p-1) := by
    unfold threshold cost
    split <;> omega
  calc
    _ ≤ p^(Nat.clog p (2*ordCompl[p] m)-1+(3*m.factorization p-1)) := Nat.pow_le_pow_right hp.pos e
    _ ≤ p*ordCompl[p] m*p^(3*m.factorization p-1) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (g.le.trans (Nat.mul_le_mul_right _ hp.two_le))
    _ = ordCompl[p] m*p^(3*m.factorization p) := by
      rw [mul_comm p, mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega)]
    _ = _ := by
      have u : ordCompl[p] m*p^(m.factorization p)=m := Nat.div_mul_cancel (Nat.ordProj_dvd m p)
      rw [mul_comm 3, pow_mul, pow_succ' _ 2, ← mul_assoc, u]

theorem period_cap (hm:1<m) : exactFormula m≤m^(m.primeFactors.card+2) := by
  have P : IsPeriod m (period m) := ⟨period_pos m,fun n hn => periodic m n hm hn⟩
  apply ((formula_period _ hm).1.2 P).trans
  unfold period
  apply (prod_le_prod (s:=m.primeFactors) (fun _ hp => threshold_cap hp)).trans
  rw [prod_mul_distrib,prod_const,prod_pow,←Nat.prod_primeFactors_pow_factorization (by omega : m≠0),pow_add]

noncomputable def huge (t N:ℕ) : Finset ℕ := by
  classical
  exact (upto N).filter (fun m => 1<m ∧ m^(2*rate t+2)<exactFormula m)

theorem large_rare (pn:0<N) (length:N≤scaleTop t) :
    rate t*(huge t N).card≤4*N := by
  let S := (upto N).filter Nat.Prime
  have sub : S⊆upto N := filter_subset _ _
  have pr : ∀ p∈S,p.Prime := fun _ h => (mem_filter.mp h).2
  have low := upper_mass (S:=S) t N (fun p h => ⟨pr _ h,(mem_upto.mp (sub h)).2.trans length⟩)
  apply le_trans _ (upper_tail pr sub low pn (by unfold rate;omega))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro m hm
  obtain ⟨mem,h,e⟩ := mem_filter.mp hm
  have incl : m.primeFactors ⊆ S.filter (fun p => p∣m) := by
    intro p hp
    obtain ⟨prime,d,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_upto.mpr
      ⟨prime.pos,(Nat.le_of_dvd (by omega) d).trans (mem_upto.mp mem).2⟩,prime⟩,d⟩
  have v := (Nat.pow_lt_pow_iff_right h).mp (e.trans_le (period_cap h))
  exact mem_filter.mpr ⟨mem,le_trans (by omega : 2*rate t≤m.primeFactors.card) (card_le_card incl)⟩

#print axioms period_cap
#print axioms large_rare
end Torus.Distribution
