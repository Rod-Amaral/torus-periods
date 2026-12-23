import TorusFiveBurstMoment
namespace Torus.Distribution
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a b x y : ℕ} {S T:Finset ℕ}


theorem pair_weight (pr:∀p∈S,p.Prime) (other:∀q∈T,q.Prime)
    (dis:Disjoint S T) (k t N:ℕ) (hd:0<d) :
    N*(∑m∈upto (N/d),(score S m).descFactorial k*(score T m).descFactorial t)
      ≤ (hitsK S k (N/d)+S.card^k)*hitsK T t N := by
  induction k generalizing S d with
  | zero =>
    simp only [Nat.descFactorial_zero,one_mul,pow_zero]
    have le:N≤(N/d+1)*d:=by rw [Nat.succ_mul];exact (Nat.lt_div_mul_add hd).le
    have e:hitsK S 0 (N/d)=N/d:=by simp [hitsK,size_upto]
    rw [e]
    calc
      _ = N*hitsK T t (N/d) := rfl
      _ ≤ (N/d+1)*d*hitsK T t (N/d) := Nat.mul_le_mul_right _ le
      _ ≤ _ := by rw [mul_assoc];exact Nat.mul_le_mul_left _ (hitsK_scale other t N d)
  | succ k ih =>
    simp_rw [remove_divisor,sum_mul]
    rw [sum_comm,mul_sum]
    apply le_trans (b:=∑p∈S,(hitsK (S.erase p) k (N/d/p)+S.card^k)*hitsK T t N)
    · apply sum_le_sum
      intro p hp
      rw [hitsK_weighted (pr p hp) _ _ _ pr other (disjoint_left.mp dis hp),
        Nat.div_div_eq_div_mul]
      exact (ih (S:=S.erase p) (fun q h=>pr q (mem_of_mem_erase h))
        (disjoint_of_subset_left (erase_subset _ _) dis) (Nat.mul_pos hd (pr p hp).pos)).trans
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left
          (Nat.pow_le_pow_left (card_le_card (erase_subset _ _)) _) _))
    rw [←sum_mul,sum_add_distrib,sum_const,smul_eq_mul,hitsK_rec pr,pow_succ']

theorem pair_count (pr:∀p∈S,p.Prime) (other:∀q∈T,q.Prime)
    (dis:Disjoint S T) (k t N:ℕ) :
    N*(∑m∈upto N,(score S m).descFactorial k*(score T m).descFactorial t)
      ≤ (hitsK S k N+S.card^k)*hitsK T t N := by
  simpa only [Nat.div_one] using pair_weight pr other dis k t N Nat.one_pos

#print axioms pair_count
end Torus.Distribution
