import TorusFiveRecordLower
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
variable {k a u x b:ℕ}

theorem few_prime_factors (hb:1<b) (hm:0<m) (sm:m<b^b) :
    m.primeFactors.card < 2*b := by
  let S:=m.primeFactors
  have e : (S.filter (·<b)).card ≤ b := by
    have sub : S.filter (·<b) ⊆ range b := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card sub
  have bound : b^(S.filter (fun p => ¬p<b)).card ≤ m := by
    rw [←prod_const]
    apply le_trans _ (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))
    apply le_trans _ (prod_le_prod_of_subset_of_one_le (filter_subset (fun p => ¬p<b) S)
      fun _ h _ => (Nat.mem_primeFactors.mp h).1.pos)
    exact prod_le_prod fun _ h => le_of_not_gt (mem_filter.mp h).2
  have small := (Nat.pow_lt_pow_iff_right hb).mp (bound.trans_lt sm)
  change S.card<_
  rw [←card_filter_add_card_filter_not (s:=S) (·<b)]
  omega

theorem upper_in_range (hk:4≤k) (hs:N<bandEnd (k+1)) (hi:1<m) (le:m≤N) :
    exactFormula m≤m^(8*k+9) := by
  have w := few_prime_factors (by omega:1<4*(k+1)) (by omega:0<m) (le.trans_lt hs)
  exact (period_cap hi).trans (Nat.pow_le_pow_right (by omega) (by omega))

noncomputable def record (N:ℕ) : ℕ := ((upto N).filter (1<·)).sup exactFormula

theorem record_band (hk:4≤k) (lb:bandEnd k≤N) (ub:N<bandEnd (k+1)) :
    N^(k+2)<record N^2 ∧ record N≤N^(8*k+9) := by
  obtain ⟨x,hi,_,le,lt⟩ := long_in_every_range hk lb
  have h : x∈(upto N).filter (1<·) := mem_filter.mpr ⟨mem_upto.mpr ⟨by omega,le⟩,hi⟩
  refine ⟨lt.trans_le (Nat.pow_le_pow_left (le_sup (f:=exactFormula) h) _),?_⟩
  apply Finset.sup_le
  intro m hm
  obtain ⟨mem,big⟩ := mem_filter.mp hm
  have e := (mem_upto.mp mem).2
  exact (upper_in_range hk ub big e).trans (Nat.pow_le_pow_left e _)

theorem band_exists (h:bandEnd 4≤N) :
    ∃ k,4≤k ∧ bandEnd k≤N ∧ N<bandEnd (k+1) := by
  have bigger : ∃ k:ℕ,N<bandEnd (4+k) := by
    refine ⟨N,?_⟩
    exact (Nat.lt_two_pow_self (n:=N)).trans_le
      ((Nat.pow_le_pow_left (by omega:2≤4*(4+N)) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  let j := Nat.find bigger
  have hi : N<bandEnd (4+j) := Nat.find_spec bigger
  have pos : 0<j := by
    by_contra! no
    rw [show j=0 by omega,add_zero] at hi
    omega
  have lo : ¬N<bandEnd (4+(j-1)) := Nat.find_min bigger (show j-1<j by omega)
  exact ⟨4+(j-1),by omega,le_of_not_gt lo,by rwa [show 4+(j-1)+1=4+j by omega]⟩

#print axioms record_band
#print axioms band_exists
end Torus.Distribution
