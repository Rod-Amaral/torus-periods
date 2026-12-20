import TorusAverageDigit

/-! A bound obtained by counting the directions used by one other row. -/
namespace Torus.Concentration
open Finset
variable {N P A T U : ℕ}

theorem count_bound (room : 12*N+16 < P) (pos : 1 ≤ N)
    (dirs : T ≤ N) (other : P ≤ U+A+4) (maximal : U ≤ T*A)
    (cost : T*A ≤ 8*N+4*T) (capacity : T*(3*A)+2*U ≤ T*(2*P+4)) :
    P ≤ A+4 := by
  by_cases zero : T = 0
  · rw [zero,zero_mul] at maximal
    omega
  by_cases one : T = 1
  · rw [one,one_mul] at maximal
    rw [one,one_mul,one_mul] at capacity
    omega
  have two : 2 ≤ T := by omega
  have coll : 8*N+4*T < T*A := by
    have low : 4*N+12 < A+4*T := by omega
    have h := Nat.mul_lt_mul_of_pos_left low (show 0 < T by omega)
    have z := Nat.mul_le_mul_right (T-2) dirs
    have eq : T = T-2+2 := by omega
    generalize T-2 = k at z eq
    nlinarith
  exact False.elim (cost.not_gt coll)

theorem direction_bound {ι : Type} (C : Finset ι) (D B : ι → ℕ)
    (room : 12*C.card+16 < P) (pos : 1 ≤ C.card)
    (other : P ≤ (∑ c ∈ C, B c)+A+4)
    (maximal : ∀ c ∈ C, B c ≤ A)
    (spent : (∑ c ∈ C, D c) ≤ 4*C.card)
    (inside : ∀ c ∈ C, 0 < B c → A ≤ 2*D c+4)
    (capacity : ∀ c ∈ C, 0 < B c → A+B c+D c ≤ P) :
    P ≤ A+4 := by
  let V := C.filter fun c => 0 < B c
  have eq : (∑ c ∈ V, B c) = ∑ c ∈ C, B c := by
    apply sum_subset (filter_subset _ _)
    intro c hc no
    simpa [V,hc] using no
  rw [← eq] at other
  apply count_bound (T:=V.card) room pos (card_filter_le C (fun c => 0 < B c)) other
  · exact (sum_le_sum (s:=V) (fun c h => maximal c (mem_filter.mp h).1)).trans
      (by rw [sum_const,smul_eq_mul])
  · have v := sum_le_sum (s:=V)
      (fun c h => inside c (mem_filter.mp h).1 (mem_filter.mp h).2)
    rw [sum_add_distrib,← mul_sum,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at v
    have hi := sum_le_sum_of_subset_of_nonneg (filter_subset (fun c => 0 < B c) C)
      (f:=D) (fun _ _ _ => Nat.zero_le _)
    change (∑ c ∈ V, D c) ≤ _ at hi
    omega
  have one (c) (h : c ∈ V) : 3*A+2*B c ≤ 2*P+4 := by
    obtain ⟨hc,bc⟩ := mem_filter.mp h
    have := inside c hc bc
    have := capacity c hc bc
    omega
  have v := sum_le_sum one
  rw [sum_add_distrib,← mul_sum,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at v
  rw [← mul_sum, Nat.mul_left_comm 3 V.card A] at v
  exact v

#print axioms direction_bound
end Torus.Concentration
