import TorusFiveMirrorAffine
namespace Torus.Mirror
open Finset Torus.Tree Torus.RowGraph
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y : ZMod p}
variable {a b c d e : ZMod p}

def Partial (k : F) (g : F→F) :=
    ∀ x y z : F, x≠k → y≠k → z≠k → x≠y → x≠z → y≠z →
      (g y-g x)*(z-x)≠(g z-g x)*(y-x)

theorem normalize {k s : F} (nz : a≠0)
    (arc : Partial k (fun x => a*x^2+b*x+c+s*f x)) :
    Clean (alter (fun t => f (t+k)/a) s) := by
  intro i hi j hj l hl e
  have ji := (mem_erase.mp hj).1
  have li := (mem_erase.mp hl).1
  have jn := (mem_erase.mp (mem_erase.mp hj).2).1
  have ln := (mem_erase.mp (mem_erase.mp hl).2).1
  by_contra jl
  apply arc (i+k) (j+k) (l+k) (by simpa) (by simpa) (by simpa)
    (by simpa using ji.symm) (by simpa using li.symm) (by simpa)
  have g := (div_eq_div_iff (sub_ne_zero.mpr ji) (sub_ne_zero.mpr li)).mp e
  simp only [alter] at g
  field_simp [nz] at g
  linear_combination g

theorem reflect {k : F} (big : 5<p) (nz : a≠0)
    (plus : Partial k (fun x => a*x^2+b*x+c+f x))
    (minus : Partial k (fun x => a*x^2+b*x+c-f x))
    (inj : ∀ i j:F, i≠k → j≠k → f i=f j → i=j) :
    ∃ r s:F, ∀ i:F, i≠k → f i=r+s*i := by
  let g (t:F) := f (t+k)/a
  have h : Both g := by
    constructor
    · exact normalize (b:=b) (c:=c) nz (by simpa using plus)
    exact normalize (b:=b) (c:=c) nz (by simpa [sub_eq_add_neg] using minus)
  have ig (i j:F) (hi : i≠0) (hj : j≠0) (e : g i=g j) : i=j :=
    add_right_cancel (inj (i+k) (j+k) (by simpa) (by simpa) ((div_left_inj₀ nz).mp e))
  obtain ⟨r,s,e⟩ := h.affine big ig
  refine ⟨a*r-a*s*k,a*s,?_⟩
  intro i hi
  have v := e (i-k) (sub_ne_zero.mpr hi)
  rw [show g (i-k)=f i/a by simp [g]] at v
  rw [(div_eq_iff nz).mp v]
  ring

#print axioms reflect
end Torus.Mirror
