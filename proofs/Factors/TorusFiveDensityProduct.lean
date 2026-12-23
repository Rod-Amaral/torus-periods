import TorusFiveGrowthAll
import Mathlib.Data.Nat.Choose.Factorization
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

def upto (N:ℕ) := Ico 1 (N+1)

@[simp] theorem mem_upto : m∈upto N ↔ 0<m ∧ m≤N := by
  simp only [upto,mem_Ico]; omega

@[simp] theorem size_upto (N:ℕ) : (upto N).card=N := by
  simp [upto]

theorem hits (N p:ℕ) : ((upto N).filter (fun m => p∣m)).card=N/p := by
  rw [←Nat.card_multiples']
  congr 1
  ext m
  simp only [mem_filter,mem_upto,mem_range]
  omega

theorem factorial_mass (hp:p.Prime) (le:p≤Y) :
    Y*(N.factorial.factorization p) ≤ 4*N*(Y.factorial.factorization p) := by
  have g : Y/p ≤ Y.factorial.factorization p := by
    have d := Nat.factorial_dvd_factorial (Nat.mul_div_le Y p)
    have t := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr d p
    rw [Nat.factorization_factorial_mul hp] at t
    omega
  have a : Y ≤ 2*p*(Y/p) := by
    have e := Nat.lt_div_mul_add (a:=Y) hp.pos
    have b := Nat.div_pos le hp.pos
    have c := Nat.le_mul_of_pos_left p b
    rw [mul_assoc,mul_comm p]
    omega
  have b : p*N.factorial.factorization p ≤ 2*N := by
    have e := Nat.mul_le_mul_left (p-1) (Nat.factorization_factorial_le_div_pred hp N)
    have w := e.trans (Nat.mul_div_le N (p-1))
    have := hp.two_le
    exact (Nat.mul_le_mul_right _ (by omega : p≤2*(p-1))).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left 2 w)
  calc
    _ ≤ (2*p*(Y/p))*N.factorial.factorization p := Nat.mul_le_mul_right _ a
    _ = 2*(p*N.factorial.factorization p)*(Y/p) := by ring
    _ ≤ 2*(2*N)*(Y.factorial.factorization p) := Nat.mul_le_mul (Nat.mul_le_mul_left _ b) g
    _ = _ := by ring

theorem smooth_prod (sub:S⊆upto N)
    (smooth:∀ m∈S,∀ p:ℕ,p.Prime → p∣m → p≤Y) :
    (∏ m∈S,m)^Y ∣ Y.factorial^(4*N) := by
  have nz : ∀ m∈S,m≠0 := fun _ h => (mem_upto.mp (sub h)).1.ne'
  have nz' := prod_ne_zero_iff.mpr nz
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ nz') (pow_ne_zero _ (Nat.factorial_ne_zero _))).mp
  intro p
  simp only [Nat.factorization_pow,smul_apply,smul_eq_mul]
  by_cases pr:p.Prime
  · by_cases le:p≤Y
    · have h := prod_dvd_prod_of_subset S (upto N) (fun x => x) sub
      rw [upto,prod_Ico_id_eq_factorial] at h
      have g := (Nat.factorization_le_iff_dvd nz' (Nat.factorial_ne_zero N)).mpr h p
      exact (Nat.mul_le_mul_left Y g).trans (factorial_mass pr le)
    rw [Nat.factorization_prod_apply nz,sum_eq_zero (fun m hm =>
      Nat.factorization_eq_zero_of_not_dvd (fun dv => le (smooth m hm p pr dv))),mul_zero]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ pr,mul_zero]
  exact Nat.zero_le _

#print axioms smooth_prod
end Torus.Distribution
