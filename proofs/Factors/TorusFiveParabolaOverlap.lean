import TorusFiveParabolaChart

/-! Specialize the project's tangent-interpolation argument to a complete affine graph. -/
namespace Torus.Parabola
open Interp Finset

private theorem pole_unique {K : Type} [Field K] (W X Y : K) (hn : X^2-W*Y ≠ 0)
    (x y : K) (hx : X-W*x = 0) (hy : X-W*y = 0) : x = y := by
  have hw : W ≠ 0 := by
    intro e
    simp [e] at hx
    simp [e,hx] at hn
  exact mul_left_cancel₀ hw ((sub_eq_zero.mp hx).symm.trans (sub_eq_zero.mp hy))

private theorem project_twice {K : Type} [Field K] (W X Y x : K) (hn : X-W*x ≠ 0) :
    X-W*((Y-X*x)/(X-W*x)) = (X^2-W*Y)/(X-W*x) ∧
    Y-X*((Y-X*x)/(X-W*x)) = (X^2-W*Y)/(X-W*x)*x := by
  have hn' : X-x*W ≠ 0 := by rwa [mul_comm x]
  constructor <;> field_simp [hn,hn'] <;> ring

theorem overlap {p : ℕ} [Fact p.Prime] (ho : 2 < p)
    {f : ZMod p → ZMod p} {B : Finset (XY p)} (ha : Arc (graph f)) (hb : Arc B)
    (cb : B.card ≤ p+1) (hsize : 3 ≤ B.card)
    (out : ¬B ⊆ graph f) (missing : ¬graph f ⊆ B) :
    (graph f ∩ B).card ≤ 2*(p+2-B.card)+2 := by
  have hp : p.Prime := Fact.out
  let A := graph f
  have two : (2 : ZMod p) ≠ 0 := by
    have nd : ¬p ∣ 2 := fun d => Nat.not_le_of_lt ho (Nat.le_of_dvd (by decide) d)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
  obtain ⟨z,hz,za⟩ := Finset.not_subset.mp out
  obtain ⟨O,hO,ob⟩ := Finset.not_subset.mp missing
  let d := p+2-B.card
  obtain ⟨C,hC⟩ := coordinates ho ha O hO
  have on : C.O ∉ B := hC.symm ▸ ob
  obtain ⟨T⟩ := tangents (d:=d) hp ho hb (by unfold d;omega) hsize
  obtain ⟨Q,dq,sk,q⟩ := residual C T on
  obtain ⟨R,dr,r,rr⟩ := external C T z hz za
  have xo (x) (hx : x ∈ A ∩ B) : x ≠ C.O := fun e => on (e ▸ (mem_inter.mp hx).2)
  have xz (x) (hx : x ∈ A ∩ B) : x ≠ z := fun e => za (e ▸ (mem_inter.mp hx).1)
  have inj : Set.InjOn C.param ↑(A ∩ B) := fun x hx y hy =>
    C.inj x (mem_inter.mp hx).1 (xo x hx) y (mem_inter.mp hy).1 (xo y hy)
  have value (x) (hx : x ∈ A ∩ B) :
      R (C.param x) * C.W x^d = T.value x z :=
    (r x (mem_inter.mp hx).1 (xo x hx)).trans
      (T.sym x (mem_inter.mp hx).2 z hz (xz x hx)).symm
  let U (x : ZMod p) := C.X z - C.W z*x
  let V (x : ZMod p) := C.Y z - C.X z*x
  have hn := C.ext z za
  apply le_of_not_gt
  intro size
  apply obstruction (U:=U) (V:=V) two hn size inj dq sk
    ((constDeg 1 _).sub (varDeg.scale _)) ((constDeg 1 _).sub (varDeg.scale _))
    dr (pole_unique _ _ _ hn)
  · intro x h
    obtain ⟨h₁,h₂⟩ := project_twice (C.W z) (C.X z) (C.Y z) x h
    exact ⟨h₁,h₂,rr x h⟩
  · intro x hx h
    apply T.nz x (mem_inter.mp hx).2 z hz (xz x hx)
    change T.value x z = 0
    rw [← value x hx,h,zero_mul]
  · intro x hx h
    apply mul_right_cancel₀ (pow_ne_zero d (C.nz x (mem_inter.mp hx).1 (xo x hx)))
    rw [value x hx,q x hx z (V (C.param x) / U (C.param x)) (mul_div_cancel₀ _ h).symm]
    unfold U V
    ring

#print axioms overlap
end Torus.Parabola
