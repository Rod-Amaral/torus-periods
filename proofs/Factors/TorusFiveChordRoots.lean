import TorusFiveChordGradient
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

variable {D Q:Polynomial (ZMod p)} {x:ZMod p}

theorem lift_root (h:eval x Q=0) (lt:k<p) (d:(X-C x)^k ∣ derivative Q) :
    (X-C x)^(k+1) ∣ Q := by
  induction k with
  | zero=>rw [pow_one];exact dvd_iff_isRoot.mpr h
  | succ k ih=>
    obtain ⟨V,rfl⟩:=ih (by omega) ((pow_dvd_pow _ (Nat.le_succ k)).trans d)
    have dz:(X-C x)^(k+1) ∣ derivative ((X-C x)^(k+1))*V:=
      (dvd_add_left (dvd_mul_right _ (derivative V))).mp (by rwa [←derivative_mul])
    rw [derivative_pow,Nat.add_sub_cancel,derivative_sub,derivative_X,derivative_C,sub_zero,
      mul_one,mul_comm (C _) _,mul_assoc,pow_succ] at dz
    have e:=(mul_dvd_mul_iff_left (pow_ne_zero k (X_sub_C_ne_zero x))).mp dz
    have u:eval x (C ((↑(k+1:ℕ)):F)*V)=0:=dvd_iff_isRoot.mp e
    rw [eval_mul,eval_C] at u
    have ne:((↑(k+1:ℕ)):F)≠0:=fun v=>lt.not_ge
      (Nat.le_of_dvd (Nat.succ_pos k) ((ZMod.natCast_eq_zero_iff _ _).mp v))
    rw [pow_succ _ (k+1)]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr ((mul_eq_zero.mp u).resolve_left ne))

theorem chain_root (g:ℕ→P) (step:∀i,g (i+1)=D*derivative (g i))
    (nz:eval x D≠0) (lt:k<p) (eq:∀i,i<k→eval x (g i)=0) :
    (X-C x)^k ∣ g 0 := by
  induction k generalizing g with
  | zero=>simp
  | succ k ih=>
    have h:=(ih (fun i=>g (i+1)) (fun i=>step (i+1)) (by omega) (fun i l=>eq _ (by omega)))
    rw [step] at h
    exact lift_root (eq _ (by omega)) (by omega) ((prime_X_sub_C x).pow_dvd_of_dvd_mul_left _
      (fun z=>nz (dvd_iff_isRoot.mp z)) h)

theorem weighted_roots (S:Finset F) (ne:Q≠0) (h:∀x∈S,(X-C x)^k ∣ Q) :
    S.card*k≤Q.natDegree := by
  have c : ∏x∈S,(X-C x)^k ∣ Q := by
    apply prod_dvd_of_coprime _ h
    intro x _ y _ n
    exact (pairwise_coprime_X_sub_C (s:=id) Function.injective_id n).pow
  have e:=natDegree_le_of_dvd c ne
  rw [natDegree_prod_of_monic _ _ (fun x _=>(monic_X_sub_C x).pow _)] at e
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one,sum_const,smul_eq_mul] using e

#print axioms chain_root
#print axioms weighted_roots
end
end Torus.Chord
