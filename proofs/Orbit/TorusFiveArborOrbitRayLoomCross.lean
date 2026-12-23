import TorusFiveArborOrbitRayLoomExact
namespace Torus.Duplex.Loom
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]

open Torus.High Ridge Ridge.Palette
variable {K N M y x h g:ℕ}


variable {D z u v k f:ℕ}

def cadence (q:ℕ):=8*(q-1)*(q+(q-1))+4
def cushion (q:ℕ):=q+(q-1)^2+1

omit [Fact q.Prime] in
theorem cadence_size (O:2<q):
    8*(q-1)≤cadence q ∧ 0<cadence q ∧ 0<cushion q:=by
  unfold cadence cushion
  have :=Nat.le_mul_of_pos_right (8*(q-1)) (by omega:0<q+(q-1))
  omega

omit [Fact q.Prime] in
theorem crossing (O:2<q) (L:cadence q≤z)
    (I:cadence q*z≤q*M-K) (J:q*M-K<cadence q*(z+1))
    (W:8*(q-1)*z≤M) (H:cushion q*h≤z)
    (E:t=M-8*(q-1)*z+h):
    K+(q-1)*(M-t)+z<q*t ∧ t≤M ∧
    (q-1)*(8*z-h)≤M-t ∧ q*t≤K+((q-1)^2+1)*(8*z-h):=by
  have C:=cadence_size O
  have R:h≤z:=(Nat.le_mul_of_pos_left h C.2.2).trans H
  have B:=Nat.mul_le_mul_right z (show 8≤8*(q-1) by omega)
  have V:M-t=8*(q-1)*z-h:=by omega
  have U:K+cadence q*z≤q*M:=by
    have :=Nat.mul_pos C.2.1 (show 0<z by omega)
    omega
  have D: q*t+q*(8*(q-1)*z)=q*M+q*h:=by rw [←mul_add,←mul_add];congr 1;omega
  have S:=Nat.mul_le_mul_left ((q-1)^2+1) (show h≤8*z by omega)
  have P:=Nat.mul_le_mul_left (q-1) (show h≤8*z by omega)
  have F:=Nat.le_mul_of_pos_left h (show 0<q-1 by omega)
  rw [V,Nat.mul_sub,Nat.mul_sub (q-1),Nat.mul_sub ((q-1)^2+1)]
  refine ⟨?_,by omega,?_,?_⟩
  · have Z:=Nat.mul_le_mul_left (q-1) (show h≤8*(q-1)*z by omega)
    have G:K+(q-1)*(8*(q-1)*z)+z<q*t:=by
      unfold cadence at U
      nlinarith only [U,D,Nat.zero_le (q*h),show 0<z by omega]
    omega
  · rw [show (q-1)*(8*z)=8*(q-1)*z by ring]
    omega
  have G:q*t+((q-1)^2+1)*h≤K+((q-1)^2+1)*(8*z):=by
    have A:q*M<K+cadence q*(z+1):=by omega
    unfold cadence at A L
    unfold cushion at H
    nlinarith only [D,A,L,H,Nat.zero_le z]
  omega

end Torus.Duplex.Loom
