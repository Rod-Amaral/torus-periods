import TorusFiveFallCuts
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ} {i l:ZMod p} {c:ℤ}

theorem Feasible.cut_absent (h : Feasible p a (n+d) z) (b : Prefix p a d z) {r:F}
    (absent : ∀ x<p^a, load a d r z x=0) :
    ∃ w, Feasible p a n w ∧ ∀ x<p^a, load a 0 r w x=0 := by
  induction d generalizing z with
  | zero => exact ⟨_,h,absent⟩
  | succ d ih =>
    have q := prefix_quiet h.lip b absent
    have step := h.cut q
    apply ih step
    · intro x hx y hy
      have e := b x hx y hy
      rw [pow_succ',cut_diff h.lip q hx hy] at e
      exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp e
    intro x hx
    rw [←shift_load h.lip q d r hx]
    exact absent _ hx

theorem Separated.absent_nonzero (s : Separated a d z i l c) (h : Feasible p (a+1) n z)
    (li : l≠i) (nc : (c:F)≠0) :
    ∃ r:F, r≠0 ∧ ∀ x<p^a, load a d r (child z i) x=0 := by
  let r:F := (c:F)/(l-i)
  have nr : r≠0 := div_ne_zero nc (sub_ne_zero.mpr li)
  refine ⟨r,nr,?_⟩
  intro x hx
  apply whole_branch h.free h.lip nr li hx
  intro y hy
  rw [matchAt,show 0+1+d=d+1 by omega,mul_assoc]
  apply (s x hx y hy).trans
  rw [pow_succ]
  apply Int.ModEq.mul_left'
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm

theorem Separated.sharp (ha : 1<a) (s : Separated a d z i l c)
    (h : Feasible p (a+1) n z) (li : l≠i) (nc : (c:F)≠0) :
    heightIndex p a + d + 2 ≤ n := by
  by_contra! no
  obtain ⟨r,nr,ar⟩ := s.absent_nonzero h li nc
  have b := h.raise_height (b:=heightIndex p a+d+1) (by omega)
  obtain ⟨w,hw,aw⟩ := (b.restrict i).cut_absent (s.initial h.lip) ar
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
  obtain ⟨x,hx,eq⟩ := minimum_fill (by omega : 0<k) hw nr
  have pos := Nat.pow_pos (prime p).pos (n:=k)
  exact pos.ne' (eq.symm.trans (aw x hx))

#print axioms Separated.sharp
end Torus.Pencil
