import TorusFiveBinaryParam

/-! The two parametrizations are related by a projective transformation
fixing the chosen point at infinity. -/
namespace Torus.BinaryCases.Geo
variable {p : ℕ} [Fact p.Prime] {A B : Finset (XY p)} {O : XY p}

def raw (w x y z l m n t : ZMod p) : V p :=
  (w+x*t,y+z*t,l+m*t+n*t^2)

omit [Fact p.Prime] in
theorem Axes.forms3 (C : Axes A O) :
    Form (fun x => (C.F x).1) ∧ Form (fun x => (C.F x).2.1) ∧ Form (fun x => (C.F x).2.2) := by
  refine ⟨?_,?_,?_⟩
  · simpa [dot] using C.forms (1,0,0)
  · simpa [dot] using C.forms (0,1,0)
  · simpa [dot] using C.forms (0,0,1)

theorem Axes.first_two (C : Axes A O) {f : XY p → ZMod p}
    (hf : Form f) (zero : f O = 0) :
    ∃ a b : ZMod p, ∀ P, f P = a*(C.F P).1 + b*(C.F P).2.1 := by
  obtain ⟨⟨a,b,c⟩,h⟩ := C.span f hf
  have e := h O
  simp only [zero,dot,C.zeroW,C.zeroX,mul_zero,zero_add] at e
  have ce := (mul_eq_zero.mp e.symm).resolve_right C.nzY
  exact ⟨a,b,fun t => by simpa [dot,ce] using h t⟩

theorem Axes.independent (C : Axes A O) (D : Axes B O) {w x y z : ZMod p}
    (e : ∀ t, (C.F t).1 = w*(D.F t).1 + x*(D.F t).2.1)
    (h : ∀ t, (C.F t).2.1 = y*(D.F t).1 + z*(D.F t).2.1) :
    w*z - x*y ≠ 0 := by
  intro bad
  let a := C.curve.pt 0
  let b := C.curve.pt 1
  have zero : (C.F a).1*(C.F b).2.1 - (C.F a).2.1*(C.F b).1 = 0 := by
    rw [e a,e b,h a,h b]
    linear_combination ((D.F a).1*(D.F b).2.1 - (D.F a).2.1*(D.F b).1)*bad
  obtain ⟨i,hi,ai⟩ := C.curve.rep 0
  obtain ⟨j,hj,bj⟩ := C.curve.rep 1
  unfold a b at zero
  rw [ai,bj] at zero
  simp [sm,mono,hi,hj] at zero

theorem compare_axes (C : Axes A O) (D : Axes B O) :
    ∃ w x y z l m n : ZMod p, w*z - x*y ≠ 0 ∧ n ≠ 0 ∧
      Nonempty (Trace B O C.F (raw w x y z l m n)) := by
  obtain ⟨hf,hg,hh⟩ := C.forms3
  obtain ⟨w,x,e⟩ := D.first_two hf C.zeroW
  obtain ⟨y,z,h⟩ := D.first_two hg C.zeroX
  obtain ⟨⟨l,m,n⟩,q⟩ := D.span _ hh
  have nz : n ≠ 0 := by
    intro hn
    have ep := q O
    simp [dot,D.zeroW,D.zeroX,hn,C.nzY] at ep
  refine ⟨w,x,y,z,l,m,n,C.independent D e h,nz,
    ⟨⟨D.curve.pt,D.curve.mem,D.curve.away,D.curve.cover,?_⟩⟩⟩
  intro t
  obtain ⟨d,hd,ed⟩ := D.curve.rep t
  refine ⟨d,hd,?_⟩
  apply Prod.ext
  · rw [e,ed]; unfold sm mono raw; ring
  apply Prod.ext
  · rw [h,ed]; unfold sm mono raw; ring
  rw [q,ed]
  unfold dot sm mono raw
  ring

#print axioms compare_axes
end Torus.BinaryCases.Geo
