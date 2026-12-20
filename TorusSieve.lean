import TorusKernel

/-!
# Inclusion-exclusion for simultaneous modular constraints

For a list of homogeneous integer rows, the count of pairs of vectors
avoiding every simultaneous zero is an alternating sum of products of
kernel sizes. Its evaluation uses only integers, gcds and row operations.
-/
namespace Torus.Sieve
open Pivot

variable {m n k : ℕ}

def Avoid (m n : ℕ) (fs : List (Row k)) (x y : Fin k → ℤ) : Prop :=
  ∀ f ∈ fs, ¬ ((m:ℤ) ∣ f x ∧ (n:ℤ) ∣ f y)

instance (m n : ℕ) (fs : List (Row k)) (x y : Fin k → ℤ) : Decidable (Avoid m n fs x y) :=
  inferInstanceAs (Decidable (∀ f ∈ fs, ¬ ((m:ℤ) ∣ f x ∧ (n:ℤ) ∣ f y)))

/-- Unfolding once per row sums over the sublists without allocating the powerset.
The second list contains the rows already imposed as equalities. -/
def alternating (m n : ℕ) : List (Row k) → List (Row k) → ℤ
  | [], es => (kernel m es : ℤ) * kernel n es
  | f :: fs, es => alternating m n fs es - alternating m n fs (f :: es)

/-- Equivalent nonrecursive expression, with one term per subset of rows. -/
theorem signed_sum (fs es : List (Row k)) :
    alternating m n fs es = (fs.sublists'.map fun t =>
      (-1:ℤ)^t.length * ((kernel m (t.reverse ++ es):ℤ) * kernel n (t.reverse ++ es))).sum := by
  induction fs generalizing es with
  | nil => simp [alternating]
  | cons f fs ih =>
    rw [alternating,ih,ih,List.sublists'_cons,List.map_append,List.sum_append,sub_eq_add_neg,
      List.sum_neg,List.map_map,List.map_map]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    simp [pow_succ]

private def score (m n : ℕ) (fs es : List (Row k)) (x y : Fin k → ℤ) : ℤ :=
  if Avoid m n fs x y ∧ Solves m es x ∧ Solves n es y then 1 else 0

private theorem score_step (f : Row k) (fs es : List (Row k)) (x y : Fin k → ℤ) :
    score m n (f::fs) es x y = score m n fs es x y - score m n fs (f::es) x y := by
  unfold score
  have hav : Avoid m n (f::fs) x y ↔
      ¬ ((m:ℤ) ∣ f x ∧ (n:ℤ) ∣ f y) ∧ Avoid m n fs x y := by simp [Avoid]
  have eq (d : ℕ) (z : Fin k → ℤ) : Solves d (f::es) z ↔ (d:ℤ) ∣ f z ∧ Solves d es z := by
    simp [Solves]
  simp only [hav,eq]
  by_cases hm : (m:ℤ) ∣ f x
  · by_cases hn : (n:ℤ) ∣ f y <;> simp [hm,hn]
  · simp [hm]

private theorem alternating_eq (hm : 0 < m) (hn : 0 < n) (fs es : List (Row k)) :
    alternating m n fs es =
      ∑ x : Fin k → Fin m, ∑ y : Fin k → Fin n, score m n fs es (liftVec x) (liftVec y) := by
  induction fs generalizing es with
  | nil =>
    rw [alternating, kernel_eq hm, kernel_eq hn]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    have h : Avoid m n [] (liftVec x) (liftVec y) := by simp [Avoid]
    simp only [score,h,true_and]
    split <;> simp_all
  | cons f fs ih =>
    rw [alternating,ih,ih]
    simp_rw [score_step,Finset.sum_sub_distrib]

theorem alternating_pos (hm : 0 < m) (hn : 0 < n) (fs : List (Row k)) :
    0 < alternating m n fs [] ↔
    ∃ (x : Fin k → Fin m) (y : Fin k → Fin n), Avoid m n fs (liftVec x) (liftVec y) := by
  rw [alternating_eq hm hn]
  have hnneg (x : Fin k → Fin m) (y : Fin k → Fin n) :
      0 ≤ score m n fs [] (liftVec x) (liftVec y) := by
    unfold score; split <;> decide
  rw [Finset.sum_pos_iff_of_nonneg (fun x _ => Finset.sum_nonneg fun y _ => hnneg x y)]
  simp only [Finset.mem_univ,true_and]
  apply exists_congr
  intro x
  rw [Finset.sum_pos_iff_of_nonneg (fun y _ => hnneg x y)]
  simp [score, Solves]
  apply exists_congr
  intro y
  split <;> simp_all

end Torus.Sieve
