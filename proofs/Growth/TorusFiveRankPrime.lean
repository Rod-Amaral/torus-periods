import TorusFiveRankClean
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

theorem prime_cut (hy:scaleTop t≤Y) (X:ℕ) : 32^t*(band Y X).card≤4*X:=by
  by_cases pos:0<X
  · let k:=Nat.clog 2 X
    have le:X≤2^k:=Nat.le_pow_clog (by decide) X
    have lt:2^k≤2*X:=by
      by_cases a:1<X
      · have d:0<k:=Nat.clog_pos (by decide) a
        rw [show k=k-1+1 by omega,pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self 2 a).le
      have e:X=1:=by omega
      simp [k,e]
    have sub:band Y X⊆primesUp (2^k):=by
      intro q hq
      obtain ⟨pq,l⟩:=up_iff.mp (mem_filter.mp hq).1
      exact up_iff.mpr ⟨pq,l.trans le⟩
    apply (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
    calc
      _ = ∏_q∈band Y X,scaleTop t:=by rw [pow_mul,prod_const];rfl
      _ ≤ ∏q∈band Y X,q:=prod_le_prod (fun _ z=>hy.trans (mem_filter.mp z).2.le)
      _ ≤ ∏q∈primesUp (2^k),q:=prod_le_prod_of_subset_of_one_le sub
        (fun _ z _=>(up_iff.mp z).1.pos)
      _ ≤ 4^(2^k):=dyadic_product k
      _ = 2^(2*2^k):=by rw [pow_mul];rfl
      _ ≤ _:=Nat.pow_le_pow_right (by decide) (by omega)
  have e:X=0:=by omega
  have empty:band Y X=∅:=eq_empty_iff_forall_notMem.mpr fun p hp=>
    (up_iff.mp (mem_filter.mp hp).1).1.pos.not_ge
      ((up_iff.mp (mem_filter.mp hp).1).2.trans_eq e)
  simp [empty]

def placed (P X:ℕ) (S:Finset ℕ) := across S (fun m=>band P (X/m))

theorem placed_bound (hy:scaleTop t≤P) (z:Cost S B) (X:ℕ) :
    32^t*(placed P X S).card ≤ 4*B*X:=by
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum,mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left 4 (z X))
  rw [mass,mul_sum]
  exact sum_le_sum (fun m _=>
    (Nat.mul_le_mul_left _ card_image_le).trans (prime_cut hy (X/m)))

#print axioms placed_bound

end Torus.Distribution.Rank
