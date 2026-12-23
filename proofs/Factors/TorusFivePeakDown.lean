import TorusFivePeakLock
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d t k:ℕ} {i:ZMod p}

theorem DecidedBy.down (f:DecidedBy p (a+1) (t+1) (d+1) z)
    (lip:Lip p z) (i:F) : DecidedBy p a t d (child z i) := by
  intro x hx y hy e
  have b := f _ (put_lt i hx) _ (put_lt i hy)
    (by rw [dx,pow_succ']; exact mul_dvd_mul_left _ e)
  rw [dy lip,pow_succ'] at b
  exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp b

theorem Prefix.down (b:Prefix p (a+1) (d+1) z) (lip:Lip p z) (i:F) :
    Prefix p a d (child z i) := by
  intro x hx y hy
  have e := b _ (put_lt i hx) _ (put_lt i hy)
  rw [dy lip,pow_succ'] at e
  exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp e

theorem first_if_children (lip:Lip p z) (b:∀ i:F, Prefix p a d (child z i)) :
    DecidedBy p (a+1) 1 (d+1) z := by
  intro x hx y hy eq
  obtain ⟨i,u,hu,rfl⟩ := breakdown hx
  obtain ⟨l,v,hv,rfl⟩ := breakdown hy
  rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff] at eq
  simp only [Int.cast_natCast,put_cast] at eq
  subst l
  exact Int.modEq_iff_dvd.mp ((b i).mod_put lip hu hv)

theorem index_steps (p:ℕ) [Fact p.Prime] (ha:0<a) (t:ℕ) :
    heightIndex p a+t≤heightIndex p (a+t) := by
  induction t with
  | zero => simp
  | succ t ih => exact (Nat.succ_le_succ ih).trans (index_grows p (by omega : 0<a+t))

theorem Feasible.index_le (ha:1<a) (h:Feasible p a n z) : heightIndex p a≤n := by
  by_contra! e
  have high := index_high p ha
  have g := h.raise_height (b:=heightIndex p a-1) (by omega)
  have := (feasible_iff (by omega : 0<a)
    (by omega : a≤heightIndex p a-1)).mp ⟨_,g⟩
  omega

#print axioms first_if_children
#print axioms index_steps
end Torus.Pencil
