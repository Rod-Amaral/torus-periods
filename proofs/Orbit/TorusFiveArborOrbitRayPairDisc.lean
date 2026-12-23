import TorusFiveArborOrbitRayQuadTerms

namespace Torus.OrbitRay.Jet
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

variable {I:Type} {t z:I→K} {i j k:I} {p:ℕ}

variable {a b c l r f s u:K}

def disc {R:Type} [CommRing R] (a b c l r f t z:R):R:=
  ((b-2*c*t)*z+l-r*t)^2-4*(a-b*t+c*t^2)*(c*z^2+r*z+f)

theorem disc_eq {R:Type} [CommRing R] (a b c l r f t z:R):
    disc a b c l r f t z=quadraticForm (r^2-4*c*f) (2*b*r-4*c*l) (b^2-4*a*c)
      (4*b*f-2*l*r) (2*b*l-4*a*r) (l^2-4*a*f) t z:=by
  unfold disc quadraticForm
  ring

theorem restriction (t z:I→K) (i:I) (a b c l r f:K):
    traceOn t z i (curve a b c l r f)=C (a-b*t i+c*t i^2)*X^2+
       C ((b-2*c*t i)*z i+l-r*t i)*X+C (c*z i^2+r*z i+f):=by
  simp only [curve,quadraticForm,map_add,map_mul,map_pow,map_sub,map_ofNat,
    traceOn_C,traceOn_X,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem split_terms (B:traceOn t z i (curve a b c l r f)=(X-C s)^2*C u):
    a-b*t i+c*t i^2=u ∧ disc a b c l r f (t i) (z i)=0:=by
  rw [restriction,show (X-C s)^2*C u=C u*X^2+C (-2*s*u)*X+C (s^2*u) by
    simp only [map_mul,map_pow,map_neg,map_ofNat];ring] at B
  have U:=congrArg (fun P:K[X]=>P.coeff 2) B
  have V:=congrArg (fun P:K[X]=>P.coeff 1) B
  have W:=congrArg (fun P:K[X]=>P.coeff 0) B
  simp only [coeff_add,coeff_C_mul,coeff_X,coeff_X_pow,coeff_C] at U V W
  norm_num at U V W
  refine ⟨U,?_⟩
  rw [disc,U,V,W]
  ring

theorem parallel {R:Type} [CommRing R] (a b c l r f t x y:R):
    4*(a-b*t+c*t^2)*quadraticForm a b c l r f x y=
      (2*(a-b*t+c*t^2)*x+(b-2*c*t)*(y+t*x)+l-r*t)^2-
        disc a b c l r f t (y+t*x):=by
  unfold disc quadraticForm
  ring

end
end Torus.OrbitRay.Jet
