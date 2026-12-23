import TorusFiveArborMixModel
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

def test {R:Type} [CommRing R] (r s d e h a b x y:R):R:=
  let P:=r*x^2+s*x*y+d*y^2
  let U:=e*(a*P)+h*y^2
  let V:=a*(e*P+h*y^2)+b*x*y
  (a*P-d*y^2)*V^2-x*U*(s*V*y+r*x*U)

def check (K:Param p) (α β x y:F):F:=test K.r K.s K.d K.e K.h α β x y

variable {K:Param p}

theorem left (A:α≠0) (B:α≠1) (D:K.d≠0) (β:F):check K α β 0 1≠0:=by
  convert mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr B) D)
    (pow_ne_zero 2 (mul_ne_zero A K.good)) using 1
  unfold check test
  ring

theorem right (A:α≠0) (B:α≠1) (E:K.e≠0) (β:F):check K α β 1 0≠0:=by
  convert mul_ne_zero (sub_ne_zero.mpr B)
    (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero A E)) (pow_ne_zero 3 K.nz)) using 1
  unfold check test
  ring

theorem root (Z:z≠0) (D:x=z*y) (W:w≠0)
    (A:K.R w=α*K.R z) (B:K.Z w=α*K.Z z+β):check K α β x y=0:=by
  let P:=K.r*x^2+K.s*x*y+K.d*y^2
  let U:=K.e*(α*P)+K.h*y^2
  let V:=α*(K.e*P+K.h*y^2)+β*x*y
  have E:P=K.R z*y^2:=by unfold P Param.R;rw [D];ring
  have L (v:F) (N:v≠0):K.Z v*v=K.e*K.R v+K.h:=div_mul_cancel₀ _ N
  have R:α*P-K.d*y^2=(K.r*w^2+K.s*w)*y^2:=by rw [E,←mul_assoc,←A];unfold Param.R;ring
  have M:w*y*V=x*U:=by
    unfold V U
    rw [E,D,←mul_assoc α (K.R z),←A]
    linear_combination z*y^3*(L w W)-α*w*y^3*(L z Z)-w*z*y^3*B
  change (α*P-K.d*y^2)*V^2-x*U*(K.s*V*y+K.r*x*U)=0
  rw [R,mul_assoc K.r x U,←M]
  ring

#print axioms root

end
end Torus.Mirror.Spin.Mixing
