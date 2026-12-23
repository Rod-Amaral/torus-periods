import TorusFiveFirstLeast
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
open scoped Classical

theorem late_bound (hn:1<N) (sub:S⊆upto N)
    (late:∀ m∈S,m^K<firstFull m) (large:∀ m∈S,N≤m^2) :
    K*S.card≤12*N := by
  apply (Nat.pow_le_pow_iff_right hn).mp
  calc
    _ = ∏ _m∈S,N^K := by rw [prod_const,←pow_mul]
    _ ≤ ∏ m∈S,(firstFull m)^2 := by
      apply prod_le_prod
      intro m h
      have u := Nat.pow_le_pow_left (large m h) K
      rw [←pow_mul,mul_comm 2,pow_mul] at u
      exact u.trans (Nat.pow_le_pow_left (late _ h).le _)
    _ ≤ ∏ m∈upto N,(firstFull m)^2 :=
      prod_le_prod_of_subset_of_one_le sub fun m _ _ => Nat.pow_pos (first_pos _)
    _ ≤ (N.factorial^6)^2 := by
      rw [prod_pow]
      exact Nat.pow_le_pow_left (first_product _) _
    _ ≤ ((N^N)^6)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.factorial_le_pow _) _) _
    _ = _ := by rw [←pow_mul,←pow_mul];congr 1;ring

noncomputable def lateWidths (K N:ℕ) := (upto N).filter (fun m => m^K<firstFull m)

theorem early (hd:1<D) (len:D^2≤N) : D*(lateWidths (12*D) N).card ≤ 2*N := by
  have hn := (Nat.one_lt_pow (by decide : 2≠0) hd).trans_le len
  let S := lateWidths (12*D) N
  have sub : S⊆upto N := filter_subset _ _
  have small := small_count len (by omega:0<D) ((filter_subset (fun m => m^2<N) S).trans sub)
    (fun _ hm => (mem_filter.mp hm).2)
  have rest := late_bound hn ((filter_subset (fun m => ¬m^2<N) S).trans sub)
    (K:=12*D) (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
    (fun _ h => le_of_not_gt (mem_filter.mp h).2)
  rw [mul_assoc] at rest
  change D*S.card≤_
  rw [←card_filter_add_card_filter_not (s:=S) (fun m => m^2<N),mul_add]
  omega

#print axioms early
end Torus.Distribution
