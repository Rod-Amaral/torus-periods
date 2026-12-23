import TorusFiveStackUnified
import TorusFiveVoteDelay
namespace Torus.Stack
open Finset Pencil Distribution
open scoped Classical
variable {a b d m n p q r P : ℕ} {l:List ℕ} {s:Finset ℕ}

theorem smaller (hm:0<m) (hn:0<n) (h:tau m n=2*m) (hd:0<d) (dv:d∣m) :
    tau d n=2*d := by
  obtain ⟨k,rfl⟩:=dv
  exact full_dvd_width hd hn (Nat.pos_of_mul_pos_left hm) h

theorem at_power (hm:0<m) (hn:0<n) (h:tau m n=2*m) (hp:p.Prime) :
    tau (ordProj[p] m) (ordProj[p] n) = 2*ordProj[p] m := by
  have g:=smaller hm hn h (Nat.ordProj_pos m p) (Nat.ordProj_dvd m p)
  have co:=Nat.coprime_ordCompl hp hn.ne'
  have cp:=(co.pow_left (m.factorization p)).mul_left (co.pow_left (n.factorization p))
  have red:=strip _ _ _ (Nat.ordProj_pos m p) (Nat.ordProj_pos n p)
    (Nat.ordCompl_pos p hn.ne') cp
  rw [Nat.mul_div_cancel' (Nat.ordProj_dvd n p)] at red
  exact red.symm.trans g

theorem minimum_order (hm:0<m) (hn:0<n) (h:tau m n=2*m) (mem:p∈m.primeFactors) :
    floorExp p (m.factorization p) ≤ n.factorization p := by
  obtain ⟨hp,d,_⟩:=Nat.mem_primeFactors.mp mem
  exact full_lower hp (hp.factorization_pos_of_dvd hm.ne' d) (at_power hm hn h hp)

theorem required (hm:0<m) (hn:0<n) (h:tau m n=2*m) : m^2∣2*n := by
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hm.ne') (by positivity)).mp
  intro p
  rw [Nat.factorization_pow,Nat.factorization_mul (by decide : 2 ≠ 0) hn.ne',
    add_apply,smul_apply,smul_eq_mul]
  by_cases he : p ∈ m.primeFactors
  · have le := minimum_order hm hn h he
    unfold floorExp at le
    split at le
    next t =>
      subst p
      rw [Nat.prime_two.factorization_self]
      omega
    · omega
  · have zero : m.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      simp only [Nat.mem_primeFactors,not_and,ne_eq] at he
      tauto
    rw [zero,mul_zero]
    exact Nat.zero_le _

theorem repeat_cost (hm:0<m) (hn:0<n) (h:tau m n=2*m)
    (hp:p.Prime) (odd:2<p) (multi:1<m.factorization p) :
    2*m.factorization p+1 ≤ n.factorization p := by
  let _ : Fact p.Prime:=⟨hp⟩
  exact (odd_index multi odd).trans ((power_full_iff hp (by omega:0<m.factorization p)).mp
    (at_power hm hn h hp))

#print axioms required
#print axioms repeat_cost
end Torus.Stack
