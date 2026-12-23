import TorusFiveMirrorLaurent
namespace Torus.Mirror
open Finset Torus.Tree Torus.RowGraph
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y : ZMod p}
variable {a b c d e : ZMod p}

theorem pole_zero (big : 5<p) {r s t : F}
    (h : ∀ i:F, i≠0 → i^2*(r+s*i+t*i^2) = -6*a-4*b*i-2*c*i^2+2*d*i^3+4*e*i^4) :
    a=0 ∧ b=0 := by
  have two := RowGraph.two_ne (p:=p) (by omega)
  have three := three_ne (p:=p) (by omega)
  have five : (5:F)≠0 := by
    have nd : ¬p∣5 := fun d => Nat.not_le_of_lt big (Nat.le_of_dvd (by decide) d)
    simpa using mt (ZMod.natCast_eq_zero_iff 5 p).mp nd
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 two) three) five)
    linear_combination 15*(h 1 one_ne_zero+h (-1) (by simp)) -
      6*(h 2 two+h (-2) (neg_ne_zero.mpr two)) + h 3 three+h (-3) (neg_ne_zero.mpr three)
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 two) three)
  linear_combination 8*(h 1 one_ne_zero-h (-1) (by simp)) -
    (h 2 two-h (-2) (neg_ne_zero.mpr two))

theorem Both.quadratic (h : Both f) (big : 5<p) : Quad f := by
  obtain ⟨a,b,c,d,e,l⟩ := h.expansion (by omega)
  obtain ⟨r,s,t,w⟩ := (h.quads (by omega)).2.2
  obtain ⟨az,bz⟩ := pole_zero (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (r:=r) (s:=s) (t:=t) big
    (fun i hi => by rw [←w i hi];exact l.residual (by omega) hi)
  exact ⟨c,d,e,fun i hi => by simpa [az,bz] using l.eq i hi⟩

#print axioms Both.quadratic
end Torus.Mirror
