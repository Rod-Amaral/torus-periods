import TorusFiveSigned

/-! Three projected ordinates on any inclined base line. -/
namespace Torus.Five.Balanced
open Torus.Pencil
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a b t : ℤ}

theorem projected (ht : Valid T) (small : d ≤ 3) (bn : (b:K) ≠ 0)
    {i j k p q r x y z s c : ℤ} (sn : (s:K) ≠ 0)
    (ij : (i:K) ≠ j) (ik : (i:K) ≠ k) (jk : (j:K) ≠ k)
    (I : Occurs T d a b t (i+5*p) (c+s*i+5*x))
    (J : Occurs T d a b t (j+5*q) (c+s*j+5*y))
    (K0 : Occurs T d a b t (k+5*r) (c+s*k+5*z)) :
    ((j:K)-k)*(x-s*p) + ((k:K)-i)*(y-s*q) + ((i:K)-j)*(z-s*r) ≠ 0 := by
  intro e
  have five : (5:K) = 0 := by decide
  obtain ⟨u,hu,vu⟩ := I
  obtain ⟨v,hv,vv⟩ := J
  obtain ⟨w,hw,vw⟩ := K0
  have h := five_dvd ((j-k)*(x-s*p)+(k-i)*(y-s*q)+(i-j)*(z-s*r)) (by push_cast;exact e)
  obtain ⟨m,hm⟩ := h
  have uv := different hu hv (by simpa [five] using ij)
  have uw := different hu hw (by simpa [five] using ik)
  have vw' := different hv hw (by simpa [five] using jk)
  apply det_line ht small uv uw vw' (u:=j+5*q-(i+5*p)) (w:=k+5*r-(i+5*p))
    (v:=c+s*j+5*y-(c+s*i+5*x)) (z:=c+s*k+5*z-(c+s*i+5*x)) _ _ bn
  · simpa only [add_sub_add_left_eq_sub,← mul_sub] using hv.sub hu
  · simpa only [add_sub_add_left_eq_sub,← mul_sub] using hw.sub hu
  · simpa only [add_sub_add_left_eq_sub,← mul_sub] using vv.sub vu
  · simpa only [add_sub_add_left_eq_sub,← mul_sub] using vw.sub vu
  · refine ⟨(q-p)*(z-x) - (r-p)*(y-x) - m,?_⟩
    linear_combination -5*hm
  · simpa [five] using sub_ne_zero.mpr ij.symm
  simpa [five] using sub_ne_zero.mpr ((mul_right_injective₀ sn).ne ij.symm)

#print axioms projected
end Torus.Five.Balanced
