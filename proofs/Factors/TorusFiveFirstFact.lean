import TorusFiveFirstStep
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem factorial_chunk (n:ℕ) (hq:q.Prime) : n/q ≤ n.factorial.factorization q := by
  have d := Nat.factorial_dvd_factorial (Nat.mul_div_le n q)
  have g := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr d q
  rw [Nat.factorization_factorial_mul hq] at g
  omega

theorem factorial_cost (n:ℕ) (hq:q.Prime) (le:q≤p) :
    n.factorial.factorization q*p≤ (p/q)*(3*n) := by
  have div := Nat.div_pos le hq.pos
  have bound : p≤p/q*3*(q-1) := by
    have := Nat.lt_div_mul_add (a:=p) hq.pos
    have h := hq.two_le
    rw [Nat.mul_sub_left_distrib,mul_one]
    apply Nat.le_sub_of_add_le
    have g := Nat.mul_le_mul_right q div
    have v := Nat.mul_le_mul_left (p/q) h
    nlinarith
  calc
    _ ≤ n.factorial.factorization q*(p/q*3*(q-1)) := Nat.mul_le_mul_left _ bound
    _ = p/q*(3*((q-1)*n.factorial.factorization q)) := by ring
    _ ≤ _ := by
      rw [Nat.sub_one_mul_factorization_factorial hq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem factorial_bill (n:ℕ) : (∏ q∈primesUp n, q^(n/q)) ≤ n.factorial := by
  have sub : primesUp n⊆n.factorial.primeFactors := by
    intro q h
    obtain ⟨hq,le⟩ := up_iff.mp h
    exact Nat.mem_primeFactors.mpr ⟨hq,Nat.dvd_factorial hq.pos le,Nat.factorial_ne_zero _⟩
  apply le_trans (b:=∏ q∈primesUp n, q^(n.factorial.factorization q))
  · exact prod_le_prod fun _ h => Nat.pow_le_pow_right (up_iff.mp h).1.pos
      (factorial_chunk _ (up_iff.mp h).1)
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)]
  exact prod_le_prod_of_subset_of_one_le sub (fun _ h _ =>
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.mem_primeFactors.mp h).1.ne_zero))

theorem sm_fact (hp:0<p) (n:ℕ) : smoothPart n.factorial p ≤ p^(3*n) := by
  apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
  rw [smoothPart,←prod_pow]
  calc
    _ ≤ ∏ q∈primesUp p, (q^(p/q))^(3*n) := by
      apply prod_le_prod
      intro q h
      obtain ⟨pr,le⟩ := up_iff.mp h
      rw [←pow_mul,←pow_mul]
      exact Nat.pow_le_pow_right pr.pos (factorial_cost _ pr le)
    _ ≤ (p^p)^(3*n) := by
      rw [prod_pow]
      exact Nat.pow_le_pow_left ((factorial_bill _).trans (Nat.factorial_le_pow _)) _
    _ = _ := by rw [←pow_mul,←pow_mul,mul_comm]

#print axioms sm_fact
end Torus.Distribution
