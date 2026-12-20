import TorusInterp

/-!
For a point x common to the large arc and the oval, each of its tangent
lines restricts to a quadratic with one known root. The remaining factors,
in the parameter of the oval, have a skew-symmetric evaluation matrix.
-/
namespace Torus
open Interp Finset

variable {p d : ℕ} [Fact p.Prime] {A B : Finset (XY p)}

def Tangents.value (T : Tangents B d) (x y : XY p) := T.scale x * ∏ j, T.lines x j y

private theorem factor_line (C : Chart A) {x : XY p} (hx : x ∈ A) (xo : x ≠ C.O)
    (f : XY p → ZMod p) (form : Form f) (zero : f x = 0) :
    ∃ b c : ZMod p, ∀ y, f y = b * (C.X y - C.W y * C.param x) +
      c * (C.Y y - C.X y * C.param x) := by
  obtain ⟨a,b,c,h⟩ := C.span f form
  have ha : a+b*C.param x+c*(C.param x)^2 = 0 := by
    apply mul_left_cancel₀ (C.nz x hx xo)
    rw [mul_zero,← zero,h x,C.valX x hx xo,C.valY x hx xo]
    ring
  refine ⟨b+c*C.param x,c,fun y => ?_⟩
  rw [h y]
  linear_combination C.W y * ha

private theorem residual_one (C : Chart A) (T : Tangents B d)
    {x : XY p} (hx : x ∈ A) (xb : x ∈ B) (xo : x ≠ C.O) :
    ∃ Q : ZMod p → ZMod p, Deg d Q ∧
    ∀ y v, C.Y y - C.X y * C.param x = (C.X y - C.W y * C.param x)*v →
      T.value x y = (C.W x)^d * (C.X y - C.W y*C.param x)^d * Q v := by
  choose b c hc using fun j => factor_line C hx xo _ (T.form x xb j) (T.van x xb j)
  let Q (v : ZMod p) := ((C.W x)^d)⁻¹ * (T.scale x * ∏ j, (b j+c j*v))
  refine ⟨Q, ?_, ?_⟩
  · have hd := degProd (s:=univ) (fun j _ => (constDeg 1 (b j)).add (varDeg.scale (c j)))
    rw [card_univ, Fintype.card_fin,mul_one] at hd
    exact (hd.scale _).scale _
  intro y v hv
  let u := C.X y - C.W y*C.param x
  have h (j : Fin d) : T.lines x j y = u * (b j + c j*v) := by
    rw [hc j y,hv]
    unfold u
    ring
  unfold Tangents.value Q
  simp only [h,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  unfold u
  have hn := C.nz x hx xo
  field_simp
  simp only [mul_comm v]

theorem residual (C : Chart A) (T : Tangents B d) (ho : C.O ∉ B) :
    ∃ Q : XY p → ZMod p → ZMod p, (∀ x ∈ A ∩ B, Deg d (Q x)) ∧
      (∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ≠ y → Q x (C.param y) = -Q y (C.param x)) ∧
      ∀ x ∈ A ∩ B, ∀ z v, C.Y z - C.X z*C.param x = (C.X z - C.W z*C.param x)*v →
        T.value x z = C.W x^d * (C.X z - C.W z*C.param x)^d * Q x v := by
  classical
  have xo (x) (hx : x ∈ A ∩ B) : x ≠ C.O := fun e => ho (e ▸ (mem_inter.mp hx).2)
  choose q hd he using fun x : ↥(A ∩ B) =>
    residual_one C T (mem_inter.mp x.2).1 (mem_inter.mp x.2).2 (xo x x.2)
  let Q (x : XY p) := if h : x ∈ A ∩ B then q ⟨x,h⟩ else fun _ => 0
  have hq (x) (hx : x ∈ A ∩ B) : Q x = q ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨Q, fun x hx => (hq x hx).symm ▸ hd ⟨x,hx⟩, ?_, ?_⟩
  · have hh (x) (hx : x ∈ A ∩ B) (y) (hy : y ∈ A ∩ B) :
        T.value x y = (C.W x * C.W y * (C.param y-C.param x))^d * Q x (C.param y) := by
      have ex := C.valX y (mem_inter.mp hy).1 (xo y hy)
      have ey := C.valY y (mem_inter.mp hy).1 (xo y hy)
      rw [hq x hx,he ⟨x,hx⟩ y (C.param y) (by dsimp; rw [ex,ey]; ring)]
      simp only [ex,← mul_pow]
      ring
    intro x hx y hy n
    have ax := (mem_inter.mp hx).1
    have ay := (mem_inter.mp hy).1
    have diff : C.param y ≠ C.param x :=
      fun h => n (C.inj x ax (xo x hx) y ay (xo y hy) h.symm)
    have non := mul_ne_zero (mul_ne_zero (C.nz x ax (xo x hx)) (C.nz y ay (xo y hy)))
      (sub_ne_zero.mpr diff)
    have e : T.value x y = (-1:ZMod p)^(d+1)*T.value y x :=
      T.sym x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 n
    rw [hh x hx y hy,hh y hy x hx,pow_succ] at e
    apply mul_left_cancel₀ (pow_ne_zero d non)
    rw [e]
    calc
      _ = ((-1:ZMod p)^d * (C.W y * C.W x * (C.param x-C.param y))^d) *
          (-Q y (C.param x)) := by ring
      _ = _ := by rw [← mul_pow]; ring
  · intro x hx
    rw [hq x hx]
    exact he ⟨x,hx⟩

end Torus
