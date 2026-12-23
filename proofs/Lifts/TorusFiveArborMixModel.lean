import TorusFiveArborCopiesReview
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

structure Param (p:ℕ) where
  r:ZMod p
  s:ZMod p
  d:ZMod p
  e:ZMod p
  h:ZMod p
  nz:r≠0
  alt:d≠0 ∨ e≠0
  good:e*d+h≠0

def param (D:Curve p) (y:F) (P:2<p) (N:delta D y≠0):Param p where
  r:= -D.a^2
  s:=D.a*(2*(1-D.a)*y-D.b)
  d:=(D.a-1)*delta D y
  e:=D.a^2+D.a
  h:=D.a*delta D y
  nz:=neg_ne_zero.mpr (pow_ne_zero _ D.bend)
  alt:=by
    by_cases Q:D.a=1
    · right
      rw [Q,one_pow,one_add_one_eq_two]
      exact Torus.Chord.two_ne P
    exact Or.inl (mul_ne_zero (sub_ne_zero.mpr Q) N)
  good:=by
    convert mul_ne_zero (pow_ne_zero 3 D.bend) N using 1
    ring

variable {K:Param p}

def Param.R (K:Param p) (x:F):F:=K.r*x^2+K.s*x+K.d
def Param.Z (K:Param p) (x:F):F:=(K.e*K.R x+K.h)/x

def shift (D:Curve p) (y:F):F:=y-(D.a+1)*(2*(1-D.a)*y-D.b)

theorem valR (P:2<p) (N:delta D y≠0) (v:F):
    (param D y P N).R (v-y)=slope D y v:=by
  simp only [Param.R,param,slope,jac]
  ring

theorem valZ (P:2<p) (N:delta D y≠0) (V:v≠y):
    (param D y P N).Z (v-y)=
    (param D y P N).r*(offset D y v-shift D y)+(param D y P N).e*(param D y P N).s:=by
  have:=sub_ne_zero.mpr V
  simp only [Param.Z,Param.R,param,offset,jac,delta,height,shift]
  field_simp
  ring

#print axioms valZ

end
end Torus.Mirror.Spin.Mixing
