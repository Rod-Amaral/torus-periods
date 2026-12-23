import TorusFiveArborOrbitRayBrookGrid
namespace Torus.Duplex.Ridge.Brook
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {B T:Finset (G q)}


variable {w:Pt q→Pt q}

def imageY (g:G q):F:=(act g (some 0)).getD 0

theorem finite_x (J:g∈bunch B):act g none=some (imageX g):=by
  have E:=(mem_filter.mp J).2.1
  unfold imageX
  cases K:act g none with
  | none=>contradiction
  | some x=>rfl

theorem Grid.finite_y (Z:Grid B w c) (J:g∈bunch B):act g (some 0)=some (imageY g):=by
  obtain ⟨A,C,D⟩:=mem_filter.mp J
  have E:w (act g none)=act g (some 0):=by
    rw [←Z.respects.2.2 g (mem_filter.mp A).1,Z.infinity]
  unfold imageY
  cases K:act g (some 0) with
  | none=>
    have H:=Z.respects.2.1 (act g none)
    rw [E,K,Z.infinity] at H
    exact False.elim (D H.symm)
  | some x=>rfl

theorem Grid.quad (Z:Grid B w c) (J:g∈bunch B):
    imageY g*(imageX g-1-c)= -c:=by
  obtain ⟨a,b,t,d,H⟩:=chart.exists' g
  have X:=H.infinite (finite_x J)
  have Y:=H.finite (Z.finite_y J)
  have M:=H.finite (Z.kept (mem_filter.mp J).1)
  have N:=H.finite (mem_filter.mp (mem_filter.mp J).1).2
  have T:t≠0:=by
    intro E
    apply H.1
    rw [X,E]
    ring
  have D:d=t*(imageX g-1-c):=by
    apply mul_left_cancel₀ (sub_ne_zero.mpr Z.distinct)
    linear_combination -M+N+(c-1)*X
  apply mul_left_cancel₀ T
  linear_combination N-X-Y-imageY g*D+D

theorem Grid.scale (Z:Grid B w c) (I:f∈stay B none) (x:F):
    act f (some x)=some (Rivulet.slope f*x):=by
  obtain ⟨A,E⟩:=mem_filter.mp I
  have V:act f (some 0)=some 0:=by rw [←Z.infinity,Z.respects.2.2 f A,E]
  have H:fixes f:=E
  rw [H.eval]
  simp [bias,V]

theorem Grid.ratio (Z:Grid B w c) (I:f∈stay B none) (J:g∈bunch B)
    {u v:G q} (U:u∈stay B none) (V:v∈bunch B)
    (E:act f (act g none)=act u (act v none)):
    imageX g=imageX v ∨ imageX g=1+c-imageX v:=by
  have R:act f (act g (some 0))=act u (act v (some 0)):=by
    rw [←Z.infinity,Z.respects.2.2 g (mem_filter.mp (mem_filter.mp J).1).1,
      Z.respects.2.2 f (mem_filter.mp I).1,Z.respects.2.2 v (mem_filter.mp (mem_filter.mp V).1).1,
      Z.respects.2.2 u (mem_filter.mp U).1,E]
  rw [finite_x J,finite_x V,Z.scale I,Z.scale U,Option.some.injEq] at E
  rw [Z.finite_y J,Z.finite_y V,Z.scale I,Z.scale U,Option.some.injEq] at R
  have Y:imageX g*imageY v=imageX v*imageY g:=by
    apply mul_left_cancel₀ (show fixes f from (mem_filter.mp I).2).ne
    linear_combination imageY v*E-imageX v*R
  have D:(imageX g-imageX v)*(imageX g-(1+c-imageX v))=0:=by
    apply mul_left_cancel₀ Z.nonzero
    linear_combination -(imageX g-1-c)*(imageX v-1-c)*Y
      +imageX g*(imageX g-1-c)*(Z.quad V)-imageX v*(imageX v-1-c)*(Z.quad J)
  exact (mul_eq_zero.mp D).imp sub_eq_zero.mp sub_eq_zero.mp

end
end Torus.Duplex.Ridge.Brook
