import TorusTreeUnit
import Mathlib.Algebra.Polynomial.Derivative

/-! Coefficients of an inverse product of linear factors in characteristic p. -/
namespace Torus.Pencil
open Finset Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type}

def factors (s : Finset ι) (g : ι → ZMod p) : (ZMod p)[X] :=
  ∏ i ∈ s, (1 - C (g i) * X)

def h (s : Finset ι) (g : ι → ZMod p) (n : ℕ) :=
  ((factors s g)^(p-1)).coeff n

theorem factors_one (s : Finset ι) (g : ι → ZMod p) :
    (factors s g).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [factors,eval_prod]

@[simp] theorem h_zero (s : Finset ι) (g : ι → ZMod p) : h s g 0 = 1 := by
  rw [h,coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,factors_one,one_pow]

theorem vanish (s : Finset ι) (g : ι → ZMod p) :
    (X : (ZMod p)[X])^p ∣ factors s g ^ p - 1 := by
  have xd : (X : (ZMod p)[X]) ∣ factors s g - 1 := by
    rw [X_dvd_iff,coeff_sub,factors_one]
    simp
  simpa only [sub_pow_char,one_pow] using pow_dvd_pow_of_dvd xd p

theorem step [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (g : ι → ZMod p) {n : ℕ} (hn : n+1 < p) :
    h (insert i s) g (n+1) = h s g (n+1) + g i * h (insert i s) g n := by
  let a := 1 - C (g i) * X
  have ev : (X : (ZMod p)[X])^p ∣ a^p - 1 := by
    simpa [factors,a] using vanish ({i} : Finset ι) g
  have eq : a * (factors (insert i s) g)^(p-1) - (factors s g)^(p-1) =
      (a^p - 1) * (factors s g)^(p-1) := by
    have hh : factors (insert i s) g = a * factors s g := prod_insert hi
    rw [hh,mul_pow,← mul_assoc,← pow_succ',Nat.sub_one_add_one (Tree.prime p).ne_zero,
      sub_mul,one_mul]
  have div : X^p ∣ a * (factors (insert i s) g)^(p-1) - (factors s g)^(p-1) :=
    eq ▸ dvd_mul_of_dvd_left ev _
  have low := X_pow_dvd_iff.mp div _ hn
  dsimp only [a] at low
  rw [sub_mul,one_mul,mul_assoc,coeff_sub,coeff_sub,coeff_C_mul,mul_comm X,coeff_mul_X] at low
  unfold h
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp low)

theorem homogeneous (s : Finset ι) (a b : ι → ZMod p) (n : ℕ) (hn : n < p) :
    ∃ P : (ZMod p)[X], P.natDegree ≤ n ∧ P.coeff n = h s a n ∧
      ∀ x : ZMod p, P.eval x = h s (fun i => a i*x+b i) n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    refine ⟨C (h ∅ a n),by simp,?_,?_⟩
    · cases n with
      | zero => simp
      | succ n =>
        rw [coeff_eq_zero_of_natDegree_lt (by simp)]
        unfold h
        rw [show factors ∅ a = 1 by simp [factors],one_pow,
          coeff_eq_zero_of_natDegree_lt (by simp)]
    · simp [h,factors]
  | @insert i s hi ih =>
    induction n with
    | zero => exact ⟨1,by simp,by simp,by simp⟩
    | succ n prev =>
      obtain ⟨P,hP,cP,eP⟩ := ih (n+1) hn
      obtain ⟨Q,hQ,cQ,eQ⟩ := prev (by omega)
      refine ⟨P + (Q*X)*C (a i) + Q*C (b i),?_,?_,?_⟩
      · apply natDegree_add_le_of_degree_le
        · apply natDegree_add_le_of_degree_le hP
          exact (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans (by rw [natDegree_X]; omega))
        exact (natDegree_mul_C_le _ _).trans (by omega)
      · rw [coeff_add,coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_C,
          coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < n+1),cP,cQ,step hi a hn]
        ring
      · intro x
        rw [eval_add,eval_add,eval_mul,eval_mul,eval_mul,eval_C,eval_C,eval_X,eP,eQ,
          step hi _ hn]
        ring

end
end Torus.Pencil
