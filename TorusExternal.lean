import TorusInterp

/-!
The projective involution of the conic determined by an external point z
preserves the root-pair of each line through z. Evaluate the polynomial
of such a line on the transformed parameter and clear its denominator.
-/
namespace Torus

open Interp

private theorem fixed_quad {K : Type} [Field K] (a b c W X Y x : K)
    (h : a*W+b*X+c*Y=0) (hn : X-W*x ≠ 0) :
    a + b*((Y-X*x)/(X-W*x)) + c*((Y-X*x)/(X-W*x))^2 =
    ((X^2-W*Y)/(X-W*x)^2) * (a + b*x + c*x^2) := by
  have hn' : X-x*W ≠ 0 := by rwa [mul_comm x]
  field_simp [hn,hn']
  linear_combination (Y-2*X*x+W*x^2)*h

theorem external {p d : ℕ} [Fact p.Prime] {A B : Finset (XY p)}
    (C : Chart A) (T : Tangents B d) (z : XY p) (hz : z ∈ B) (_ho : z ∉ A) :
    ∃ R : ZMod p → ZMod p, Deg (d+d) R ∧
    (∀ x ∈ A, x ≠ C.O → R (C.param x) * C.W x ^ d =
      (-1:ZMod p)^(d+1)*(T.scale z * ∏ i, T.lines z i x)) ∧
    ∀ x, C.X z - C.W z*x ≠ 0 →
      R ((C.Y z - C.X z*x)/(C.X z - C.W z*x)) =
      (((C.X z)^2 - C.W z*C.Y z)/(C.X z-C.W z*x)^2)^d * R x := by
  choose a b c e using fun i => C.span _ (T.form z hz i)
  let F (i : Fin d) (x : ZMod p) := a i + b i*x + c i*x^2
  have deg (i) : Deg 2 (F i) := by
    have d1 := ((constDeg 1 (a i)).add (varDeg.scale (b i))).mul (constDeg 1 1)
    have d2 := (varDeg.mul varDeg).scale (c i)
    simpa only [F,mul_one,sq] using d1.add d2
  let factor := (-1:ZMod p)^(d+1)*T.scale z
  refine ⟨fun x => factor * ∏ i, F i x, ?_, ?_, ?_⟩
  · have h := (degProd (s:=Finset.univ) (F:=F) (fun i _ => deg i)).scale factor
    simpa only [Finset.card_univ,Fintype.card_fin,mul_two] using h
  · intro x hx xn
    have el (i) : T.lines z i x = F i (C.param x) * C.W x := by
      rw [e i x, C.valX x hx xn, C.valY x hx xn]
      unfold F
      ring
    simp_rw [el]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    unfold factor
    ring
  · intro x hn
    have el (i) : F i ((C.Y z - C.X z*x)/(C.X z-C.W z*x)) =
        (((C.X z)^2-C.W z*C.Y z)/(C.X z-C.W z*x)^2) * F i x :=
      fixed_quad (a i) (b i) (c i) _ _ _ _ ((e i z).symm.trans (T.van z hz i)) hn
    simp_rw [el]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring

end Torus
