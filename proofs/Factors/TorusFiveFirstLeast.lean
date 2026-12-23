import TorusFiveFirstMean
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
open scoped Classical

theorem reaches (hm:1<m) : ∃ n, 0<n ∧ HasSet m n (2*m) := by
  obtain ⟨n,h,_,cap⟩ := ordered_set hm
  exact ⟨n,h,cap⟩

noncomputable def firstFull (m:ℕ) : ℕ := if h:1<m then Nat.find (reaches h) else 1

theorem first_least (hm:1<m) :
    IsLeast {n:ℕ | 0<n ∧ HasSet m n (2*m)} (firstFull m) := by
  rw [firstFull,dite_eq_left hm]
  exact ⟨Nat.find_spec _,fun _ h => Nat.find_min' _ h⟩

theorem first_pos (m:ℕ) : 0<firstFull m := by
  by_cases h:1<m
  · exact (first_least h).1.1
  simp [firstFull,h]

theorem first_dvd (hm:1<m) (per:SetPeriod m n) : firstFull m ∣ n := by
  have P := (setPeriod_iff hm).mp per
  have f := first_least hm
  have value : tau m (firstFull m)=2*m := (tau_bound _ _).antisymm
    ((tau_isGreatest hm (first_pos _)).2 f.1.2)
  rw [P.reduce hm (first_pos _)] at value
  have e : firstFull m=Nat.gcd (firstFull m) n := le_antisymm
    (f.2 ⟨Nat.gcd_pos_of_pos_left _ (first_pos _),value ▸
      (tau_isGreatest hm (Nat.gcd_pos_of_pos_left n (first_pos m))).1⟩)
    (Nat.le_of_dvd (first_pos _) (Nat.gcd_dvd_left _ _))
  exact e.symm ▸ Nat.gcd_dvd_right (firstFull m) n

theorem first_price (hm:0<m) : firstFull m ≤ price m := by
  rcases Nat.eq_or_lt_of_le hm with e|lt
  · subst m
    simp [firstFull,price,charge]
  obtain ⟨n,pos,le,h⟩ := ordered_set lt
  exact ((first_least lt).2 ⟨pos,h⟩).trans le

theorem first_product (N:ℕ) : (∏ x∈upto N,firstFull x) ≤ N.factorial^6 :=
  le_trans (prod_le_prod fun _ h => first_price (mem_upto.mp h).1) (average_price N)

#print axioms first_least
#print axioms first_dvd
#print axioms first_product
end Torus.Distribution
