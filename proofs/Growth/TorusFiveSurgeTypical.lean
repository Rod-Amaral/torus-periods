import TorusFiveSurgeMeasure
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

open Filter Real
open scoped Topology

variable {M R:ℕ→ℕ}

theorem individual (h:m∈rareSet N r) (g:m∉excess N r d) (_d0:0<d) :
    r<m.primeFactors.card ∧ d*m.primeFactors.card≤(d+1)*r ∧
    ∃P,IsLeast {P | SetPeriod m P} P ∧ m^(d*(m.primeFactors.card+2))<P^(d+1) ∧
      P≤m^(m.primeFactors.card+2):=by
  obtain ⟨_,hm,large⟩:=mem_filter.mp h
  have up:=period_cap hm
  have low:=(Nat.pow_lt_pow_iff_right hm).mp (large.trans_le up)
  have short : d*m.primeFactors.card≤(d+1)*r:=
    le_of_not_gt (fun z=>g (mem_filter.mpr ⟨h,z⟩))
  refine ⟨by omega,short,exactFormula m,(all_widths _ hm).1,?_,up⟩
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left large (Nat.succ_ne_zero d))
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by omega:0<m)
  nlinarith only [short]

theorem typical (hm:Tendsto M atTop atTop)
    (gain:Tendsto (fun i=>(R i:ℝ)/log (log (M i:ℝ))) atTop atTop)
    (size:Tendsto (fun i=>(R i:ℝ)*log (R i:ℝ)/log (M i:ℝ)) atTop (𝓝 0)) (d0:0<d) (K:ℕ) :
    ∀ᶠ i in atTop, ∃ U⊆rareSet (M i) (R i),0<(rareSet (M i) (R i)).card ∧
      K*U.card≤(rareSet (M i) (R i)).card ∧
      ∀m∈rareSet (M i) (R i),m∉U →
        R i<m.primeFactors.card ∧ d*m.primeFactors.card≤(d+1)*R i ∧
        ∃P,IsLeast {P | SetPeriod m P} P ∧ m^(d*(m.primeFactors.card+2))<P^(d+1) ∧
          P≤m^(m.primeFactors.card+2):=by
  filter_upwards [concentrate hm gain size d0,gain_of hm gain 1,
    (large_index hm).eventually (eventually_ge_atTop (K^(5*d+1)))] with i pair g hi
  refine ⟨excess (M i) (R i) d,filter_subset _ _,pair.1,?_,fun _ h v=>individual h v d0⟩
  have e:K^(5*d+1)≤2^(R i):=(show K^(5*d+1)≤R i by omega).trans (Nat.lt_two_pow_self (n:=R i)).le
  apply (Nat.pow_le_pow_iff_left (by omega:5*d+1≠0)).mp
  rw [mul_pow]
  exact (Nat.mul_le_mul_right _ e).trans pair.2

#print axioms typical

end Torus.Distribution.Surge
