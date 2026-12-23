import TorusFiveArborOrbitRayGoldCheck
namespace Torus.Duplex.Gold
open Finset
open scoped Classical
variable {q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

structure Frame (q:ℕ) [Fact q.Prime] where
  residue:q%60=59
  w:ZMod q
  c:ZMod q
  d:ZMod q
  golden:w^2=w+1
  norm:c^2+d^2= -1

theorem frame (H:q%60=59):Nonempty (Frame q):=by
  obtain ⟨w,W⟩:=root H
  obtain ⟨c,d,C⟩:=ZMod.sq_add_sq q (-1)
  exact ⟨⟨H,w,c,d,W,C⟩⟩

variable (f:Frame q)

include f in
theorem Frame.two:(2:F)≠0:=by
  simpa using nz f.residue (n:=2) (by decide) (by decide)

include f in
theorem Frame.four:(4:F)≠0:=by
  simpa using nz f.residue (n:=4) (by decide) (by decide)

theorem Frame.trace {j:J} (H:j≠0):
    (pose j).a.atRoot f.w=0 ∨ (pose j).a.atRoot f.w=1 ∨
    (pose j).a.atRoot f.w=f.w ∨ (pose j).a.atRoot f.w=f.w-1:=by
  rcases traces j H with E|E|E|E <;> simp [E,A.atRoot]
  ring_nf
  simp

theorem Frame.span {i j k:I} (D:i≠j) (E:i≠k) (G:j≠k):
    (Q.det (axis i) (axis j) (axis k)).atRoot f.w≠0:=by
  have H:=f.golden
  have S:=f.four
  have A₀:f.w≠0:=by intro T;rw [T] at H;simp at H
  have B:f.w-1≠0:=by
    intro T
    rw [sub_eq_zero.mp T] at H
    exact one_ne_zero (show (1:F)=0 by linear_combination -H)
  have C:=mul_ne_zero S A₀
  have D₁:=mul_ne_zero S B
  rcases planes i j k D E G with L|L|L|L|L|L <;> rw [L] <;>
    simp only [A.atRoot,Int.cast_ofNat,Int.cast_neg,Int.cast_zero]
  · convert S using 1;ring
  · convert neg_ne_zero.mpr S using 1;ring
  · convert C using 1;ring
  · convert neg_ne_zero.mpr C using 1;ring
  · convert D₁ using 1;ring
  · convert neg_ne_zero.mpr D₁ using 1;ring

end Torus.Duplex.Gold
