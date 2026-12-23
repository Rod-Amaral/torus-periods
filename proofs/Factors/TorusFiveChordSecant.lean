import TorusFiveChordHits
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

variable {S:Finset (ZMod p)} {Q:ZMod p→Polynomial (ZMod p)} {u d:ℕ}

theorem colored_secant (hd:0<d) (size:65600*d^2≤p) (color:F→Fin d) {f g:F→F}
    (hf:Arc (Parabola.graph f)) (hg:Arc (Parabola.graph g)) :
    ∃ t x s:F, t≠x ∧ color t=color x ∧ det (t,f t) (x,f x) (s,g s)=0 := by
  have hp:2<p:=by nlinarith
  obtain ⟨A,B,E,na,h⟩:=Parabola.quadratic hp hf
  obtain ⟨a,b,c,n,r⟩:=Parabola.quadratic hp hg
  obtain ⟨t,x,s,ne,e,z⟩:=hits hd size color (a/A) ((b-B)/A) ((c-E)/A) (div_ne_zero n na)
  refine ⟨t,x,s,ne,e,?_⟩
  have w : a*s^2+(b-B)*s+(c-E)=A*((t+x)*s-t*x) := by
    field_simp at z
    linear_combination z
  simp only [det,h,r]
  linear_combination (x-t)*w

#print axioms colored_secant
end
end Torus.Chord
