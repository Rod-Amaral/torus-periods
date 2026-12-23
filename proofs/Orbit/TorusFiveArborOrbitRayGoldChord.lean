import TorusFiveArborOrbitRayGoldGeometry
namespace Torus.Duplex.Gold
open Finset
open scoped Classical
variable {q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable (f:Frame q) {i j k:I}

theorem Frame.barrier (D:i≠j) (x:F):
    (f.col j-f.col i)*(x^2-f.row i)≠(f.row j-f.row i)*(x-f.col i):=by
  intro E
  have P:=sub_ne_zero.mpr (f.distinct_col.ne (Ne.symm D))
  have U:x≠f.col i:=by
    intro L
    subst x
    exact (mul_ne_zero P (sub_ne_zero.mpr (Ne.symm (f.off i)))) (by linear_combination E)
  have V:x≠f.col j:=by
    intro L
    subst x
    exact (mul_ne_zero P (sub_ne_zero.mpr (Ne.symm (f.off j)))) (by linear_combination E)
  apply f.two_images D (some x)
  rw [f.evaluate i U,f.evaluate j V]
  apply congrArg some
  rw [div_eq_div_iff (sub_ne_zero.mpr U) (sub_ne_zero.mpr V)]
  linear_combination -E

theorem Frame.chord (i:I) (v w:F) (D:v≠w)
    (H:(w-v)*(f.row i-v^2)=(w^2-v^2)*(f.col i-v)):
    f.hue (some v)≠f.hue (some w):=by
  have E:f.row i=(v+w)*f.col i-v*w:=by
    apply mul_right_cancel₀ (sub_ne_zero.mpr D.symm)
    linear_combination H
  have N:v≠f.col i:=by
    intro L
    subst v
    exact f.off i (by rw [E];ring)
  have V:f.apply (generator i) (some v)=some w:=by
    rw [f.evaluate i N]
    apply congrArg some
    rw [div_eq_iff (sub_ne_zero.mpr N),E]
    ring
  rw [←V]
  exact f.edge i _

end Torus.Duplex.Gold
