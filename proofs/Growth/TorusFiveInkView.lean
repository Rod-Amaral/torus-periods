import TorusFiveInkLaw
namespace Torus.Mirror.Spin.Ink
open Finset
variable {p a b i j k s t x v:ℕ}

variable [Fact p.Prime] {f g:ZMod p→ZMod p}
local notation "F" => ZMod p

structure View (f g:F→F) (a b:ℕ) where
  z : F
  l : F
  A : F
  B : F
  C : F
  nz : l≠0
  na : A≠0
  first : ∀ t:F,f (z+l*t)=A*t^2+B*t+C
  second : ∀ t:F,g (z+l*t)=A*((a:F)*t^2+(b:F)*t)+B*t+C

variable {V:View f g a b}

def View.atX (V:View f g a b) (t:F) := V.z+V.l*t

theorem View.inj (V:View f g a b) : Function.Injective V.atX := by
  intro t u e
  exact mul_left_cancel₀ V.nz (add_left_cancel e)

theorem View.onto (V:View f g a b) : Function.Surjective V.atX := by
  intro w
  exact ⟨(w-V.z)/V.l,by unfold atX;rw [mul_div_cancel₀ _ V.nz];ring⟩

theorem View.separate (V:View f g a b) (h:f≠g) : a≠1 ∨ b≠0 := by
  by_contra! e
  apply h
  funext u
  obtain ⟨w,rfl⟩:=V.onto u
  simp [atX,V.first,V.second,e.1,e.2]

theorem viewpoint (hp:2<p) (hf:Arc (Parabola.graph f)) (hg:Arc (Parabola.graph g))
    (cross:∃ z, f z=g z) :
    ∃ a b:ℕ,0<a ∧ a<p ∧ b≤1 ∧ Nonempty (View f g a b) := by
  obtain ⟨z,e⟩:=cross
  obtain ⟨A,B,C,n,U⟩:=Parabola.quadratic hp hf
  obtain ⟨R,S,T,r,W⟩:=Parabola.quadratic hp hg
  let a:=R/A
  have E:a*A=R:=div_mul_cancel₀ _ n
  let D:=2*R*z+S-(2*A*z+B)
  have ex:∃ l:F,∃ b:ℕ,l≠0 ∧ b≤1 ∧ D=A*l*(b:F):=by
    by_cases h:D=0
    · exact ⟨1,0,one_ne_zero,by decide,by simp [h]⟩
    exact ⟨D/A,1,div_ne_zero h n,by decide,by rw [Nat.cast_one,mul_one,mul_div_cancel₀ _ n]⟩
  obtain ⟨l,b,L,B1,D1⟩:=ex
  refine ⟨a.val,b,ZMod.val_pos.mpr (div_ne_zero r n),a.val_lt,B1,
    ⟨⟨z,l,A*l^2,(2*A*z+B)*l,f z,L,mul_ne_zero n (pow_ne_zero _ L),?_,?_⟩⟩⟩
  · intro t
    rw [U,U];ring
  intro t
  rw [W,e,W,ZMod.natCast_zmod_val]
  unfold D at D1
  linear_combination l*t*D1 - l^2*t^2*E

#print axioms viewpoint

end Torus.Mirror.Spin.Ink
