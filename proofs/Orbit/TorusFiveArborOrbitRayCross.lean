import TorusFiveArborOrbitRayMoment
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable {K:Type} [Field K] {A B D M:K[X]} {f g:ℕ→K[X]}
variable {I:Type} [Fintype I] {t z u V:I→K} {H:I→I→K}

theorem left_delta {w v:ℕ→K[X]} (H:∀j<s+d,w j=A*v j)
    (A₁:a<s) (B:b<s) (r:ℕ→K[X]):
    delta (cross w r) d a b=A*delta (cross v r) d a b:=by
  induction d generalizing a b s with
  | zero=>rw [delta,delta,cross,cross,H a (by omega),mul_assoc]
  | succ d ih=>
    have F {x y:ℕ}:=ih (a:=x) (b:=y) (s:=s+1) (by rw [show s+1+d=s+(d+1) by omega];exact H)
    rw [delta_step,delta_step,F (by omega:a<s+1) (by omega:b+1<s+1),
      F (by omega:a+1<s+1) (by omega:b<s+1),mul_sub]

theorem right_delta {w v:ℕ→K[X]} (H:∀j<s+d,w j=A*v j)
    (A₁:a<s) (B:b<s) (r:ℕ→K[X]):
    delta (cross r w) d a b=A*delta (cross r v) d a b:=by
  induction d generalizing a b s with
  | zero=>rw [delta,delta,cross,cross,H b (by omega),mul_left_comm]
  | succ d ih=>
    have F {x y:ℕ}:=ih (a:=x) (b:=y) (s:=s+1) (by rw [show s+1+d=s+(d+1) by omega];exact H)
    rw [delta_step,delta_step,F (by omega:a<s+1) (by omega:b+1<s+1),
      F (by omega:a+1<s+1) (by omega:b<s+1),mul_sub]

theorem delta_sum (t z u V:I→K) (a b d:ℕ):
    delta (cross (moment t z u) (moment t z V)) d a b=
      ∑i,∑j,arm t i*arm t j*C (u i*z i^a*(V j*z j^b)*(z j-z i)^d):=by
  induction d generalizing a b with
  | zero=>
    simp only [delta,cross,moment,bar,sum_mul,Finset.mul_sum,map_mul,pow_zero,map_one]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  | succ d ih=>
    rw [delta_step,ih,ih,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [←mul_sub,←map_sub]
    congr 2
    rw [pow_succ,pow_succ,pow_succ]
    ring

end
end Torus.OrbitRay
