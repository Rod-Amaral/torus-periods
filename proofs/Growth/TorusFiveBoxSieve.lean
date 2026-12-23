import TorusFiveRecordPrime
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
variable {k a u x b:ℕ}

theorem exclude_bill (hm:0<m) (hn:0<n) (sq:2*n≤b^2)
    (bound:∀ p∈n.centralBinom.primeFactors,p≤2^a ∨ p∣m) :
    n.centralBinom ≤ (2*n)^b*(4^(2^a)*m) := by
  let S:=n.centralBinom.primeFactors
  have sm : S.filter (·≤b)⊆upto b := fun _ h => mem_upto.mpr
    ⟨(Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos,(mem_filter.mp h).2⟩
  let T:=S.filter (fun p=>¬p≤b)
  have big : T.filter (·≤2^a)⊆primesUp (2^a) :=by
    intro p h
    obtain ⟨i,j⟩:=mem_filter.mp h
    exact up_iff.mpr ⟨(Nat.mem_primeFactors.mp (mem_filter.mp i).1).1,j⟩
  have locked : T.filter (fun p=>¬p≤2^a)⊆m.primeFactors:=by
    intro p h
    obtain ⟨i,j⟩ := mem_filter.mp h
    have e: p∈n.centralBinom.primeFactors:=(mem_filter.mp i).1
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp e).1,(bound p e).resolve_left j,hm.ne'⟩
  have part : (∏ p ∈ T,p) ≤ 4^(2^a)*m := by
    rw [←prod_filter_mul_prod_filter_not T (·≤2^a) (fun p=>p)]
    apply Nat.mul_le_mul
    · exact le_trans (prod_le_prod_of_subset_of_one_le big fun _ h _ => (up_iff.mp h).1.pos)
        (dyadic_product a)
    exact le_trans (prod_le_prod_of_subset_of_one_le locked fun _ h _ => (Nat.mem_primeFactors.mp h).1.pos)
      (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))
  let f (p:ℕ) := p^(n.centralBinom.factorization p)
  have pay : (∏ p ∈ S with p≤b,f p) ≤ (2*n)^b := by
    refine le_trans (b:=∏ _p∈S with _p≤b,2*n) (prod_le_prod fun _ _ => factor_small hn _) ?_
    rw [prod_const]
    apply Nat.pow_le_pow_right (by positivity)
    simpa [size_upto] using card_le_card sm
  have rest : (∏ p ∈ S with ¬p≤b,f p) ≤ 4^(2^a)*m := by
    apply le_trans _ part
    apply prod_le_prod
    intro p h
    obtain ⟨_,gt⟩ := mem_filter.mp h
    have low := Nat.pow_lt_pow_left (lt_of_not_ge gt) (by decide : 2≠0)
    have hlt : n.centralBinom.factorization p < 2 := by
      by_contra! h
      have q := (Nat.pow_le_pow_right (show 0<p by omega) h).trans (factor_small hn p)
      omega
    simpa using Nat.pow_le_pow_right (show 0<p by omega) (show n.centralBinom.factorization p≤1 by omega)
  have eq : n.centralBinom=∏ p∈S,f p :=
    Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_pos n).ne'
  rw [eq,←prod_filter_mul_prod_filter_not S (·≤b) f]
  exact Nat.mul_le_mul pay rest

#print axioms exclude_bill
end Torus.Distribution
