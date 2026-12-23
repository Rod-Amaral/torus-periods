import TorusFiveArborOrbitRayDellWord
namespace Torus.Duplex.Dell
open Finset Forest
open scoped Classical
noncomputable section
variable {α β K L:Type} {n m k h d r a b q:ℕ}

open Ridge.Rivulet
variable [Fact q.Prime] {X:Fin h → Dusk.Spot q} {i j:Fin h} {u v w:Word h}
local notation "F" => ZMod q
variable {A B:Mat (ZMod q)} {p r s:Pt q} {x y z a b:ZMod q}

def sends (A:Mat F) (p r:Pt q) (x:F):Prop:=
  A.a*top p+A.b*bot p=x*top r ∧ A.c*top p+A.d*bot p=x*bot r

theorem sends.id (p:Pt q):sends (Mat.one F) p p 1:=by simp [sends,Mat.one]

theorem sends.mul (U:sends A p r x) (V:sends B r s y):sends (B.mul A) p s (y*x):=by
  simp only [sends,Mat.mul]
  constructor
  · linear_combination B.a*U.1+B.b*U.2+x*V.1
  linear_combination B.c*U.1+B.d*U.2+x*V.2

theorem sends.eigen (H:sends A p p x):x^2-A.tr*x+A.det=0:=by
  cases p with
  | none=>
    simp [sends,top,bot] at H
    rw [Mat.tr,Mat.det,H.1,H.2]
    ring
  | some t=>
    simp only [sends,top,bot,mul_one] at H
    unfold Mat.tr Mat.det
    linear_combination -A.c*H.1+(A.a-x)*H.2

theorem sends.disc (H:sends A p p x) (E:x^2=A.det) (N:x≠0):A.disc=0:=by
  have K:A.tr=2*x:=by
    apply mul_right_cancel₀ N
    linear_combination -H.eigen-E
  rw [Mat.disc,K,←E]
  ring

theorem sends.no_inf (H:sends A none none x):A.c=0:=by simpa [top,bot] using H.2

theorem sends.twice {t:Dusk.Spot q} (H:sends ((base t).mul (base t)) p r x)
    (O:Dusk.outside t):r=p ∧ x= -(base t).det:=by
  have L:t.1^2≠t.2:=O
  rw [base_det]
  cases p <;> cases r <;> simp only [sends,Mat.mul,base,top,bot,mul_one,mul_zero,
    add_zero] at H
  · exact ⟨rfl,by linear_combination -H.1⟩
  · rename_i v
    exact (L (by linear_combination H.1-v*H.2)).elim
  · exact (L (by linear_combination H.2)).elim
  rename_i a b
  have W:x=t.1^2-t.2:=by linear_combination -H.2
  have N:x≠0:=by rw [W];exact sub_ne_zero.mpr L
  refine ⟨congrArg some (mul_left_cancel₀ N ?_),by rw [W];ring⟩
  linear_combination -H.1+a*H.2

end
end Torus.Duplex.Dell
