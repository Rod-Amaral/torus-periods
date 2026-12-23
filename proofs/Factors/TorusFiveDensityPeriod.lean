import TorusFiveDensityCount
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
open scoped Classical

noncomputable def exceptional (K N:ℕ) : Finset ℕ :=
  (upto N).filter (fun m => 1<m ∧ ∃ P:ℕ, SetPeriod m P ∧ P≤m^K)

theorem exceptional_iff :
    m∈exceptional K N ↔ 1<m ∧ m≤N ∧ exactFormula m≤m^K := by
  rw [exceptional,mem_filter,mem_upto]
  constructor
  · rintro ⟨⟨_,le⟩,hm,P,hp,b⟩
    exact ⟨hm,le,((all_widths _ hm).1.2 hp).trans b⟩
  rintro ⟨hm,le,b⟩
  exact ⟨⟨by omega,le⟩,hm,_,(all_widths _ hm).1.1,b⟩

theorem superpolynomial (K D:ℕ) :
    ∃ M:ℕ,∀ N:ℕ,M≤N → D*(exceptional K N).card≤N := by
  obtain ⟨M,w⟩ := density_count (by omega : 1<4*(D+1)) (Nat.succ_pos K)
  refine ⟨M,?_⟩
  intro N hn
  have g : ∀ m∈exceptional K N,exactFormula m≤m^(K+1) := by
    intro m hm
    obtain ⟨hi,_,e⟩ := exceptional_iff.mp hm
    exact e.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have b := w N hn (exceptional K N) (filter_subset _ _) g
  rw [mul_assoc,add_mul,one_mul] at b
  omega

theorem polynomial_failure (K C D:ℕ) :
    ∃ M:ℕ,∀ N:ℕ,M≤N →
      D*((upto N).filter (fun m => 1<m ∧ ∃ P:ℕ,SetPeriod m P ∧ P≤C*m^K)).card≤N := by
  obtain ⟨M,v⟩ := superpolynomial (K+1) (2*D)
  refine ⟨M+2*D*C,?_⟩
  intro N hn
  let P (m:ℕ) := 1<m ∧ ∃ P:ℕ,SetPeriod m P ∧ P≤C*m^K
  have sub : (upto N).filter P ⊆ upto C ∪ exceptional (K+1) N := by
    intro m hm
    obtain ⟨mem,hi,z,h,e⟩ := mem_filter.mp hm
    by_cases small:m≤C
    · exact mem_union_left _ (mem_upto.mpr ⟨by omega,small⟩)
    have g : C*m^K≤m^(K+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ (le_of_not_ge small)
    exact mem_union_right _ (mem_filter.mpr ⟨mem,hi,z,h,e.trans g⟩)
  have size := (card_le_card sub).trans (card_union_le _ _)
  rw [size_upto] at size
  have u := Nat.mul_le_mul_left (2*D) size
  rw [mul_add,mul_assoc 2 D] at u
  have b := v N (by omega)
  change D*((upto N).filter P).card≤N
  omega

#print axioms exceptional_iff
#print axioms superpolynomial
#print axioms polynomial_failure
end Torus.Distribution
