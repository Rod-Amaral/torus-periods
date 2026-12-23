import TorusFiveArborOrbitRayGoldChord
namespace Torus.Duplex.Gold
open Finset
open scoped Classical
variable {q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable (f:Frame q) {i j k:I}

omit [Fact q.Prime] in
def area (g h k:Mat q):F:=
  g.a*(-h.b*k.c+k.b*h.c) - g.b*(h.c*k.a-h.a*k.c) + g.c*(-h.a*k.b+k.a*h.b)

set_option maxHeartbeats 650000 in
theorem Frame.area (i j k:I):
    Gold.area (f.mat (axis i)) (f.mat (axis j)) (f.mat (axis k))=
    2*(Q.det (axis i) (axis j) (axis k)).atRoot f.w:=by
  calc
    _= -2*(f.c^2+f.d^2)*(Q.det (axis i) (axis j) (axis k)).atRoot f.w:=by
      simp only [Gold.area,Frame.mat,scalar_zero,Q.det,plus,minus,times f.golden]
      rw [show (⟨0,0⟩:A).atRoot f.w=0 by simp [A.atRoot]]
      ring
    _=_:=by rw [f.norm];ring

theorem Frame.cap (D:i≠j) (E:i≠k) (G:j≠k):
    (f.col j-f.col i)*(f.row k-f.row i)≠(f.row j-f.row i)*(f.col k-f.col i):=by
  intro H
  apply mul_ne_zero f.two (f.span D E G)
  rw [←f.area]
  have B (l:I):(f.mat (axis l)).b= -(f.mat (axis l)).c*f.row l:=by
    linear_combination f.height l
  unfold Gold.area
  rw [←f.column,←f.column,←f.column,B,B,B]
  linear_combination (f.mat (axis i)).c*(f.mat (axis j)).c*(f.mat (axis k)).c*H

end Torus.Duplex.Gold
