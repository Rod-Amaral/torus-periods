import TorusFiveArborOrbitRayRivulet
namespace Torus.Duplex.Ridge.Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}


def act (g:G q) (p:Pt q):Pt q:=g.1 p

@[simp] theorem act_one (p:Pt q):act (1:G q) p=p:=rfl

theorem act_mul (g h:G q) (p:Pt q):act (g*h) p=act g (act h p):=rfl

@[simp] theorem cancel (g:G q) (p:Pt q):act g⁻¹ (act g p)=p:=by
  rw [←act_mul,inv_mul_cancel,act_one]

@[simp] theorem cancel' (g:G q) (p:Pt q):act g (act g⁻¹ p)=p:=by
  rw [←act_mul,mul_inv_cancel,act_one]

theorem inj (g:G q):Function.Injective (act g):=g.1.injective

theorem ext {g h:G q} (H:∀p,act g p=act h p):g=h:=
  Subtype.ext (Equiv.ext H)

def chart (g:G q) (a b c d:F):Prop:=a*d≠b*c ∧ carries g.1 a b c d

theorem chart.exists' (g:G q):∃a b c d:F,chart g a b c d:=g.2

theorem chart.eq (H:chart g a b c e) (p:Pt q):
    (a*top p+b*bot p)*bot (act g p)=(c*top p+e*bot p)*top (act g p):=H.2.eq p

theorem chart.finite (H:chart g a b c e) (E:act g (some x)=some y):
    a*x+b=(c*x+e)*y:=by
  have K:=H.eq (some x)
  rw [E] at K
  simpa [top,bot] using K

theorem chart.pole (H:chart g a b c e) (E:act g (some x)=none):
    c*x+e=0:=by
  have K:=H.eq (some x)
  rw [E] at K
  simpa [top,bot] using K.symm

theorem chart.infinite (H:chart g a b c e) (E:act g none=some y):
    a=c*y:=by
  have K:=H.eq none
  rw [E] at K
  simpa [top,bot] using K

theorem chart.affine (H:chart g a b c e) (E:act g none=none):c=0:=by
  have K:=H.eq none
  rw [E] at K
  simpa [top,bot] using K.symm

end
end Torus.Duplex.Ridge.Rivulet
