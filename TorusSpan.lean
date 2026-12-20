import TorusKernel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Maximal minors and Bézout elimination

Adjoin d times the coordinate rows. Eliminating the first column
does not change the integral span of the augmented rows.
-/
namespace Torus.Minors
open Pivot

variable {k d : ℕ}

def gen (d : ℕ) (fs : List (Row k)) : Set (Row k) :=
  {v | v ∈ fs ∨ ∃ i : Fin k, v = scale d (coord i)}

inductive Comb (T : Set (Row k)) : Row k → Prop where
  | base {v} : v ∈ T → Comb T v
  | add {v w} : Comb T v → Comb T w → Comb T (v+w)
  | mul (c : ℤ) {v} : Comb T v → Comb T (scale c v)

theorem Comb.sub {T : Set (Row k)} {v w} (h : Comb T v) (g : Comb T w) : Comb T (v-w) := by
  have e : v-w = v + scale (-1) w := by ext z; simp [sub_eq_add_neg]
  rw [e]
  exact h.add (g.mul _)

def pad (v : Row k) : Row (k+1) where
  toFun x := v (fun j => x j.succ)
  map_zero' := map_zero v
  map_add' x y := map_add v (fun j => x j.succ) (fun j => y j.succ)

@[simp] theorem eval_pad (v : Row k) (x : ℤ) (z : Fin k → ℤ) :
    pad v (vec x z) = v z := by simp [pad,vec]

theorem row_identity (f : Row (k+1)) (z : Fin (k+1) → ℤ) :
    f z = leading f*z 0 + tail f (fun j => z j.succ) := by
  have e : vec (z 0) (fun j : Fin k => z j.succ) = z := by
    funext j; cases j using Fin.cases <;> simp [vec]
  exact e ▸ expand f (z 0) (fun j => z j.succ)

def step (d : ℕ) (fs : List (Row (k+1))) : Set (Row (k+1)) :=
  {v | v = pivot d fs ∨ ∃ w ∈ gen d (reduce d fs), v = pad w}

theorem clear_eq (hd : 0 < d) {fs : List (Row (k+1))} {f : Row (k+1)} (hf : f ∈ fs) :
    pad (tail f - scale (leading f / leading (pivot d fs)) (tail (pivot d fs))) =
      f - scale (leading f / leading (pivot d fs)) (pivot d fs) := by
  apply AddMonoidHom.ext; intro z
  simp only [pad,AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddMonoidHom.sub_apply,scale_val]
  rw [row_identity f z,row_identity (pivot d fs) z]
  linear_combination z 0 * (Int.ediv_mul_cancel ((pivot_spec hd fs).2.2 _ hf))

theorem pivot_comb (d : ℕ) (fs : List (Row (k+1))) : Comb (gen d fs) (pivot d fs) := by
  suffices lift : ∀ gs : List (Row (k+1)), (∀ f ∈ gs, f ∈ fs) → Comb (gen d fs) (pivot d gs)
    from lift fs fun _ h => h
  intro gs
  induction gs with
  | nil => exact fun _ => .base (Or.inr ⟨0,rfl⟩)
  | cons g gs ih =>
    intro h
    exact .add (.mul _ (.base (Or.inl (h g List.mem_cons_self))))
      (.mul _ (ih (fun f hf => h f (List.mem_cons_of_mem _ hf))))

theorem step_in_gen (hd : 0 < d) {fs : List (Row (k+1))} {f} (hf : f ∈ step d fs) :
    Comb (gen d fs) f := by
  have pv := pivot_comb d fs
  rcases hf with rfl|⟨w,hw,rfl⟩
  · exact pv
  rcases hw with hw|⟨j,rfl⟩
  · rcases List.mem_cons.mp hw with rfl|hw
    · let c := (d:ℤ) / leading (pivot d fs)
      have e : pad (scale c (tail (pivot d fs))) =
          scale c (pivot d fs) - scale d (coord 0) := by
        apply AddMonoidHom.ext; intro z
        simp only [pad,AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddMonoidHom.sub_apply,scale_val,coord_val]
        rw [row_identity (pivot d fs) z]
        have hv : c * leading (pivot d fs) = d := Int.ediv_mul_cancel (pivot_spec hd fs).2.1
        linear_combination -z 0 * hv
      rw [e]
      exact (pv.mul c).sub (.base (Or.inr ⟨0,rfl⟩))
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hw
      rw [clear_eq hd hg]
      exact (Comb.base (Or.inl hg : g ∈ gen d fs)).sub (pv.mul _)
  · exact .base (Or.inr ⟨j.succ,rfl⟩)

theorem gen_in_step (hd : 0 < d) {fs : List (Row (k+1))} {f} (hf : f ∈ gen d fs) :
    Comb (step d fs) f := by
  have pv : Comb (step d fs) (pivot d fs) := .base (Or.inl rfl)
  rcases hf with hf|⟨i,rfl⟩
  · have hh : Comb (step d fs)
        (pad (tail f - scale (leading f / leading (pivot d fs)) (tail (pivot d fs)))) :=
      .base (Or.inr ⟨_,Or.inl (List.mem_cons_of_mem _ (List.mem_map_of_mem hf)),rfl⟩)
    rw [clear_eq hd hf] at hh
    simpa using hh.add (pv.mul (leading f / leading (pivot d fs)))
  · cases i using Fin.cases with
    | zero =>
      let c := (d:ℤ) / leading (pivot d fs)
      have hh : Comb (step d fs) (pad (scale c (tail (pivot d fs)))) :=
        .base (Or.inr ⟨_,Or.inl List.mem_cons_self,rfl⟩)
      have e : scale d (coord (0 : Fin (k+1))) =
          scale c (pivot d fs) - pad (scale c (tail (pivot d fs))) := by
        apply AddMonoidHom.ext; intro z
        simp only [pad,AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddMonoidHom.sub_apply,scale_val,coord_val]
        rw [row_identity (pivot d fs) z]
        have hv : c * leading (pivot d fs) = d := Int.ediv_mul_cancel (pivot_spec hd fs).2.1
        linear_combination -z 0 * hv
      rw [e]
      exact (pv.mul c).sub hh
    | succ i => exact .base (Or.inr ⟨_, Or.inr ⟨i,rfl⟩,rfl⟩)

end Torus.Minors
