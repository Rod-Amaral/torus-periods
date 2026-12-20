import TorusRelations
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Elimination over arbitrary integer moduli

Each step adjoins the trivial row d·x₀, and takes a Bézout combination
whose leading coefficient g is the gcd of the augmented first column.
There are g lifts of each solution of the reduced system. This also works
when the modulus is composite and every input coefficient is a nonunit.
-/
namespace Torus.Pivot

variable {k d : ℕ}

abbrev Row (k : ℕ) := (Fin k → ℤ) →+ ℤ

def coord (i : Fin k) : Row k where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl

def scale (a : ℤ) (f : Row k) : Row k where
  toFun x := a * f x
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add]

@[simp] theorem scale_val (a : ℤ) (f : Row k) (x) : scale a f x = a * f x := rfl
@[simp] theorem coord_val (i : Fin k) (x) : coord i x = x i := rfl

def vec (x : ℤ) (z : Fin k → ℤ) : Fin (k+1) → ℤ := Fin.cons x z

def leading (f : Row (k+1)) := f (vec 1 0)

def tail (f : Row (k+1)) : Row k where
  toFun z := f (vec 0 z)
  map_zero' := by
    have e : vec 0 (0 : Fin k → ℤ) = 0 := by
      funext i; cases i using Fin.cases <;> simp [vec]
    rw [e,map_zero]
  map_add' x y := by
    have e : vec 0 (x+y) = vec 0 x + vec 0 y := by
      funext i; cases i using Fin.cases <;> simp [vec]
    rw [e,map_add]

theorem expand (f : Row (k+1)) (x : ℤ) (z : Fin k → ℤ) :
    f (vec x z) = leading f*x + tail f z := by
  have e : vec x z = x • vec 1 (0 : Fin k → ℤ) + vec 0 z := by
    funext i; cases i using Fin.cases <;> simp [vec]
  rw [e,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id,mul_comm]
  rfl

def bezout (f g : Row (k+1)) : Row (k+1) :=
  scale (Int.gcdA (leading f) (leading g)) f + scale (Int.gcdB (leading f) (leading g)) g

theorem leading_bezout (f g : Row (k+1)) :
    leading (bezout f g) = ↑(Int.gcd (leading f) (leading g)) := by
  rw [Int.gcd_eq_gcd_ab]
  unfold bezout leading
  simp only [AddMonoidHom.add_apply,scale_val]
  ring

def pivot (d : ℕ) : List (Row (k+1)) → Row (k+1)
  | [] => scale d (coord 0)
  | f :: fs => bezout f (pivot d fs)

theorem pivot_spec (hd : 0 < d) (fs : List (Row (k+1))) :
    0 < leading (pivot d fs) ∧ leading (pivot d fs) ∣ (d:ℤ) ∧
    ∀ f ∈ fs, leading (pivot d fs) ∣ leading f := by
  induction fs with
  | nil => simp [pivot, leading, vec, hd]
  | cons f fs ih =>
    rw [pivot,leading_bezout]
    have h := Int.gcd_dvd_right (leading f) (leading (pivot d fs))
    refine ⟨Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right _ ih.1.ne'),
      h.trans ih.2.1, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl|hg
    · exact Int.gcd_dvd_left _ _
    · exact h.trans (ih.2.2 g hg)

def Solves (d : ℕ) (fs : List (Row k)) (z : Fin k → ℤ) : Prop :=
  ∀ f ∈ fs, (d:ℤ) ∣ f z

instance (d : ℕ) (fs : List (Row k)) (z : Fin k → ℤ) : Decidable (Solves d fs z) :=
  inferInstanceAs (Decidable (∀ f ∈ fs, (d:ℤ) ∣ f z))

theorem Solves.pivot_dvd {fs : List (Row (k+1))} {z : Fin (k+1) → ℤ}
    (h : Solves d fs z) : (d:ℤ) ∣ pivot d fs z := by
  induction fs with
  | nil => exact dvd_mul_right _ _
  | cons f fs ih =>
    rw [pivot,bezout,AddMonoidHom.add_apply,scale_val,scale_val]
    exact dvd_add (dvd_mul_of_dvd_right (h f List.mem_cons_self) _)
      (dvd_mul_of_dvd_right (ih (fun g hg => h g (List.mem_cons_of_mem _ hg))) _)

/-- Write the reduced system. The first row enforces divisibility of the
constant part of the pivot by g. The others have their first column cleared. -/
def reduce (d : ℕ) (fs : List (Row (k+1))) : List (Row k) :=
  let v := pivot d fs
  let g := leading v
  scale ((d:ℤ) / g) (tail v) ::
    fs.map (fun f => tail f - scale (leading f / g) (tail v))

theorem solve_step (hd : 0 < d) (fs : List (Row (k+1))) (x : ℤ) (z : Fin k → ℤ) :
    Solves d fs (vec x z) ↔
      Solves d (reduce d fs) z ∧ (d:ℤ) ∣ leading (pivot d fs)*x + tail (pivot d fs) z := by
  let v := pivot d fs
  let g := leading v
  obtain ⟨_,gd,gf⟩ := pivot_spec hd fs
  have eq (f) (hf : f ∈ fs) :
      (tail f - scale (leading f / g) (tail v)) z =
      f (vec x z) - (leading f / g) * v (vec x z) := by
    rw [AddMonoidHom.sub_apply,scale_val,expand f,expand v]
    have e : leading f / g * leading v = leading f := Int.ediv_mul_cancel (gf f hf)
    linear_combination x*e
  have lift : (d:ℤ) ∣ (d:ℤ) / g * tail v z ↔ g ∣ tail v z := by
    have e : (d:ℤ) / g * g = d := Int.ediv_mul_cancel gd
    have ne : (d:ℤ) / g ≠ 0 := left_ne_zero_of_mul (show (d:ℤ) / g * g ≠ 0 by
      rw [e]; exact Int.natCast_ne_zero.mpr hd.ne')
    exact (show (d:ℤ) ∣ (d:ℤ)/g * tail v z ↔ (d:ℤ)/g * g ∣ (d:ℤ)/g * tail v z by
      rw [e]).trans (mul_dvd_mul_iff_left ne)
  rw [← expand]
  constructor
  · intro h
    have hv := h.pivot_dvd
    refine ⟨?_,hv⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · apply lift.mpr
      have hh := gd.trans hv
      rw [expand] at hh
      exact (dvd_add_right (dvd_mul_right _ _)).mp hh
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hl
      rw [eq f hf]
      exact dvd_sub (h f hf) (dvd_mul_of_dvd_right hv _)
  · rintro ⟨h,hv⟩ f hf
    have ht := h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hf))
    rw [eq f hf] at ht
    exact (dvd_sub_left (dvd_mul_of_dvd_right hv _)).mp ht

end Torus.Pivot
