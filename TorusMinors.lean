import TorusSpan

/-!
# A nonrecursive expression for a modular kernel size

The gcd of maximal minors of the coefficient rows stacked over d times
the identity is the number of modular solutions. This version uses no
Smith normal form and works even with repeated or zero rows.
-/
namespace Torus.Minors
open Pivot

variable {k d : ℕ} {D c : ℤ}

def coeff (f : Row k) (i : Fin k) : ℤ := f (fun j => if j = i then 1 else 0)

def mat (r : Fin k → Row k) : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i => coeff (r i)

theorem first (r : Fin (k+1) → Row (k+1)) (i) : mat r i 0 = leading (r i) := by
  change coeff (r i) 0 = _
  unfold coeff leading
  congr 1
  funext j
  cases j using Fin.cases <;> simp [vec]

@[simp] theorem pad_first (f : Row k) : leading (pad f) = 0 := by
  rw [leading,eval_pad,map_zero]

@[simp] theorem pad_coeff (f : Row k) (j : Fin k) : coeff (pad f) j.succ = coeff f j := by
  simp [coeff,pad]

def Divides (D c : ℤ) (T : Set (Row k)) : Prop :=
  ∀ r : Fin k → Row k, (∀ i, r i ∈ T) → D ∣ c * (mat r).det

theorem Divides.lift {T : Set (Row k)} (h : Divides D c T) (r : Fin k → Row k)
    (hr : ∀ i, Comb T (r i)) : D ∣ c * (mat r).det := by
  suffices hh : ∀ s : Finset (Fin k), ∀ v : Fin k → Row k, (∀ i ∈ s, Comb T (v i)) →
      (∀ i ∉ s, v i ∈ T) → D ∣ c * (mat v).det from
    hh Finset.univ r (fun i _ => hr i) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun v _ hv => h v fun i => hv i (Finset.notMem_empty _)
  | @insert i s hi ih =>
    intro v hv hrest
    have row : ∀ w, Comb T w → D ∣ c * ((mat v).updateRow i (coeff w)).det := by
      intro w hw
      induction hw with
      | @base w hw =>
        have e : (mat v).updateRow i (coeff w) = mat (Function.update v i w) := by
          ext a b
          by_cases eq : a = i <;> simp [Matrix.updateRow_apply,mat,Function.update,eq]
        rw [e]
        apply ih
        · intro j hj
          rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
          exact hv j (Finset.mem_insert_of_mem hj)
        · intro j hj
          by_cases eq : j = i
          · simpa [eq] using hw
          rw [Function.update_of_ne eq]
          exact hrest j (by simp [hj,eq])
      | @add x y _ _ hx hy =>
        rw [show coeff (x+y) = coeff x + coeff y from rfl,Matrix.det_updateRow_add,mul_add]
        exact dvd_add hx hy
      | @mul a x _ hx =>
        rw [show coeff (scale a x) = a • coeff x from rfl,Matrix.det_updateRow_smul,mul_left_comm]
        exact dvd_mul_of_dvd_right hx _
    have hv' := row (v i) (hv i (Finset.mem_insert_self _ _))
    change D ∣ c * ((mat v).updateRow i (mat v i)).det at hv'
    rwa [Matrix.updateRow_eq_self] at hv'

theorem tail_matrix (r : Fin (k+1) → Row (k+1)) (i : Fin (k+1)) (g : Fin k → Row k)
    (e : ∀ j, r (i.succAbove j) = pad (g j)) :
    (mat r).submatrix i.succAbove Fin.succ = mat g := by
  ext j t
  change coeff (r (i.succAbove j)) t.succ = coeff (g j) t
  rw [e,pad_coeff]

theorem divides_step (fs : List (Row (k+1))) :
    Divides D c (step d fs) ↔
      Divides D (c * leading (pivot d fs)) (gen d (reduce d fs)) := by
  constructor
  · intro h g hg
    let r : Fin (k+1) → Row (k+1) := Fin.cons (pivot d fs) (fun j => pad (g j))
    have hr : ∀ i, r i ∈ step d fs := by
      intro i
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨_,hg j,by simp [r]⟩
    have e := tail_matrix r 0 g (by simp [r])
    have hh := h r hr
    rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ,e] at hh
    simpa [first,r,mul_assoc] using hh
  intro h r hr
  by_cases dup : ∃ i j, i ≠ j ∧ r i = pivot d fs ∧ r j = pivot d fs
  · obtain ⟨i,j,hij,hi,hj⟩ := dup
    have eq : mat r i = mat r j := congrArg coeff (hi.trans hj.symm)
    rw [Matrix.det_zero_of_row_eq hij eq,mul_zero]
    exact dvd_zero D
  rw [Matrix.det_succ_column_zero,Finset.mul_sum]
  apply Finset.dvd_sum
  intro i _
  rw [first]
  rcases hr i with hi|⟨w,_,hw⟩
  · have other (j : Fin k) : ∃ w ∈ gen d (reduce d fs), r (i.succAbove j) = pad w := by
      rcases hr (i.succAbove j) with hj|hj
      · exact (dup ⟨_,_,Fin.succAbove_ne i j,hj,hi⟩).elim
      exact hj
    choose g hg eg using other
    rw [hi,tail_matrix r i g eg]
    convert dvd_mul_of_dvd_right (h g hg) ((-1:ℤ)^i.val) using 1
    ring
  · simp [hw]

theorem divides_iff (hd : 0 < d) (fs : List (Row k)) :
    Divides D c (gen d fs) ↔ D ∣ c * (kernel d fs : ℤ) := by
  induction k generalizing c with
  | zero =>
    simp only [Divides, Matrix.det_isEmpty, kernel, Nat.cast_one, mul_one]
    exact ⟨fun h => h Fin.elim0 (fun i => i.elim0),fun h _ _ => h⟩
  | succ k ih =>
    have e : Divides D c (gen d fs) ↔ Divides D c (step d fs) :=
      ⟨fun h v hv => h.lift v fun i => step_in_gen hd (hv i),
        fun h v hv => h.lift v fun i => gen_in_step hd (hv i)⟩
    rw [e,divides_step,ih,kernel,Nat.cast_mul,Int.toNat_of_nonneg (pivot_spec hd fs).1.le,
      mul_assoc]

def entry (d : ℕ) (fs : List (Row k)) : (Fin fs.length ⊕ Fin k) → Row k :=
  Sum.elim fs.get (fun i => scale d (coord i))

/-- The gcd of the absolute determinants from all ordered k-tuples of
rows of the augmented matrix. Repeated rows only add zeros. -/
def delta (d : ℕ) (fs : List (Row k)) : ℕ :=
  Finset.univ.gcd fun I : Fin k → (Fin fs.length ⊕ Fin k) =>
    (mat fun j => entry d fs (I j)).det.natAbs

theorem delta_dvd_iff (fs : List (Row k)) (n : ℕ) :
    n ∣ delta d fs ↔ Divides n 1 (gen d fs) := by
  rw [delta, Finset.dvd_gcd_iff]
  constructor
  · intro h r hr
    have e (i : Fin k) : ∃ t, entry d fs t = r i := by
      rcases hr i with hi|⟨j,hj⟩
      · obtain ⟨j,hj⟩ := List.mem_iff_get.mp hi
        exact ⟨Sum.inl j,hj⟩
      · exact ⟨Sum.inr j,hj.symm⟩
    choose I hI using e
    rw [one_mul,Int.natCast_dvd]
    simpa only [hI] using h I (Finset.mem_univ _)
  · intro h I _
    rw [← Int.natCast_dvd,← one_mul (mat _).det]
    apply h
    intro i
    cases I i with
    | inl j => exact Or.inl (List.get_mem fs j)
    | inr j => exact Or.inr ⟨j,rfl⟩

theorem delta_eq_kernel (hd : 0 < d) (fs : List (Row k)) :
    delta d fs = kernel d fs := by
  have eq (n : ℕ) : n ∣ delta d fs ↔ n ∣ kernel d fs := by
    rw [delta_dvd_iff,divides_iff hd,one_mul,Int.natCast_dvd_natCast]
  exact Nat.dvd_antisymm ((eq _).mp dvd_rfl) ((eq _).mpr dvd_rfl)

#print axioms delta_eq_kernel
end Torus.Minors
