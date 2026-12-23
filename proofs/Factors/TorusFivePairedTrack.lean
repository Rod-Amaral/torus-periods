import TorusFivePairedParity
import TorusFiveParabolaPairs

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p : ℕ} [Fact p.Prime] (B : Board a p)

def Board.high (i : Idx a p) : ZMod p := ((B.f i).2/p : ℤ)
def Board.map (i : Idx a p) : XY p := (B.X i,B.high i)

theorem Board.det (odd : 2<p) {P D : Point} {i j l} (hi : i∈B.on P D)
    (hj : j∈B.on P D) (hl : l∈B.on P D) (yj : B.Y j=B.Y i) (yl : B.Y l=B.Y i)
    (ij : i≠j) (il : i≠l) (jl : j≠l) :
    Torus.det (B.map i) (B.map j) (B.map l) ≠ 0 := by
  intro d
  apply B.avoid odd ij il jl (B.line hi hj hl)
  apply restore yj yl
  rw [plane_line (Tree.prime p)]
  exact sub_eq_zero.mp d

theorem Board.arc (odd : 2<p) {P D : Point} {V : Finset (XY p)} (z : ZMod p)
    (cover : ∀ x∈V, ∃ i∈B.on P D, B.Y i=z ∧ B.map i=x) :
    Arc V := by
  intro x hx y hy w hw xy xw yw
  obtain ⟨i,hi,zi,rfl⟩ := cover x hx
  obtain ⟨j,hj,zj,rfl⟩ := cover y hy
  obtain ⟨l,hl,zl,rfl⟩ := cover w hw
  exact B.det odd hi hj hl (zj.trans zi.symm) (zl.trans zi.symm)
    (fun e => xy (congrArg B.map e)) (fun e => xw (congrArg B.map e))
    (fun e => yw (congrArg B.map e))

structure Track (z : ZMod p) (F : ZMod p → Idx a p) : Prop where
  x : ∀ r, B.X (F r)=r
  y : ∀ r, B.Y (F r)=z
  line : ∃ P D, ∀ r, F r∈B.on P D

variable {B} {F G : ZMod p → Idx a p} {z : ZMod p}

theorem Track.graph (h : Track B z F) (odd : 2<p) : Arc (Parabola.graph (B.high ∘ F)) := by
  obtain ⟨P,D,on⟩ := h.line
  apply B.arc (P:=P) (D:=D) odd z
  intro x hx
  obtain ⟨r,_,rfl⟩ := mem_image.mp hx
  exact ⟨_,on r,h.y r,Prod.ext (h.x r) rfl⟩

theorem Track.quadratic (h : Track B z F) (odd : 2<p) :
    ∃ c d e : ZMod p, c≠0 ∧ ∀ r, B.high (F r)=c*r^2+d*r+e :=
  Parabola.quadratic odd (h.graph odd)

#print axioms Track.quadratic
end Torus.Paired
