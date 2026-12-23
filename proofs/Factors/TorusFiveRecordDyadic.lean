import TorusFiveRecordSeed
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
variable {k a u x b:ℕ}

theorem binom_factor (hp:p.Prime) (lo:n<p) (hi:p≤2*n) : p∣n.centralBinom := by
  have none : ¬p∣n.factorial := by
    clear hi
    induction n with
    | zero => simpa using hp.not_dvd_one
    | succ j ih =>
      rw [Nat.factorial_succ,hp.dvd_mul]
      exact fun d => d.elim (fun h => lo.not_ge (Nat.le_of_dvd (by omega) h)) (ih (by omega))
  have g := Nat.dvd_factorial hp.pos hi
  rw [←Nat.choose_mul_factorial_mul_factorial (by omega : n≤2*n),
    show 2*n-n=n by omega,←Nat.centralBinom_eq_two_mul_choose,hp.dvd_mul,hp.dvd_mul] at g
  exact (g.resolve_right none).resolve_right none

theorem dyadic_product (k:ℕ) : (∏ p∈primesUp (2^k),p) ≤ 4^(2^k) := by
  induction k with
  | zero =>
    have t : primesUp 1=∅ := eq_empty_iff_forall_notMem.mpr
      fun _ h => (up_iff.mp h).1.one_lt.not_ge (up_iff.mp h).2
    rw [pow_zero,t,prod_empty]
    decide
  | succ k ih =>
    rw [pow_succ']
    let n := 2^k
    have sub : primesUp n⊆primesUp (2*n) := by
      intro p h
      exact up_iff.mpr ⟨(up_iff.mp h).1,(up_iff.mp h).2.trans (by omega)⟩
    have div : (∏ p∈primesUp (2*n) \ primesUp n,p) ∣ n.centralBinom := by
      apply prod_primes_dvd
      · exact fun _ h => (up_iff.mp (mem_sdiff.mp h).1).1.prime
      intro p h
      obtain ⟨v,u⟩ := mem_sdiff.mp h
      obtain ⟨pr,le⟩ := up_iff.mp v
      exact binom_factor pr (lt_of_not_ge fun d => u (up_iff.mpr ⟨pr,d⟩)) le
    rw [←prod_sdiff sub]
    apply (Nat.mul_le_mul ((Nat.le_of_dvd (Nat.centralBinom_pos _) div).trans
      (Nat.centralBinom_le_four_pow _)) ih).trans
    rw [←pow_add,two_mul]

#print axioms dyadic_product
end Torus.Distribution
