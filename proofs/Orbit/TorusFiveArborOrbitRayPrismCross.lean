import TorusFiveArborOrbitRayPrismExact
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]

open Torus.High Ridge Ridge.Palette
variable {K N M y x h g:ℕ}

variable {e z u v k f:ℕ}

def cadence (q e:ℕ):=8*(q-1)*(q+(q-1))+8*e+4
def cushion (q e:ℕ):=q+(q-1)+e+2

omit [Fact q.Prime] in
theorem cadence_size (e:ℕ) (O:2<q):
    8*(q-1)≤cadence q e ∧ 0<cadence q e ∧ 0<cushion q e:=by
  unfold cadence cushion
  have :=Nat.le_mul_of_pos_right (8*(q-1)) (by omega:0<q+(q-1))
  omega

omit [Fact q.Prime] in
theorem crossing (O:2<q) (L:cadence q e≤z)
    (I:cadence q e*z≤q*M-K) (J:q*M-K<cadence q e*(z+1))
    (W:8*(q-1)*z≤M) (H:cushion q e*h≤z)
    (E:t=M-8*(q-1)*z+h):
    K+(q-1)*(M-t)+e*((M-t)/(q-1))+z<q*t ∧ t≤M ∧
    q*t≤K+((q-1)*(M-t)+(e+2)*((M-t)/(q-1))):=by
  have C:=cadence_size e O
  have R:h≤z:=(Nat.le_mul_of_pos_left h C.2.2).trans H
  have B:=Nat.mul_le_mul_right z (show 8≤8*(q-1) by omega)
  have V:M-t=8*(q-1)*z-h:=by omega
  have U:K+cadence q e*z≤q*M:=by
    have :=Nat.mul_pos C.2.1 (show 0<z by omega)
    omega
  have T: q*t+q*(M-t)=q*M:=by rw [←mul_add,Nat.add_sub_of_le (by omega:t≤M)]
  have D:(q+(q-1))*(M-t)+(q+(q-1))*h=(q+(q-1))*(8*(q-1)*z):=by
    rw [←mul_add];congr 1;omega
  have Y:(q+(q-1))*h+(e+2)*h≤z:=by
    unfold cushion at H
    nlinarith only [H]
  have A:q*M<K+cadence q e*(z+1):=by omega
  have low:8*z-h≤(M-t)/(q-1):=by
    rw [Nat.le_div_iff_mul_le (by omega:0<q-1),Nat.sub_mul,show 8*z*(q-1)=8*(q-1)*z by ring]
    have :=Nat.le_mul_of_pos_right h (by omega:0<q-1)
    omega
  have high:(M-t)/(q-1)≤8*z:=by
    apply Nat.le_of_mul_le_mul_left _ (show 0<q-1 by omega)
    rw [show (q-1)*(8*z)=8*(q-1)*z by ring]
    exact (Nat.mul_div_le _ _).trans (by omega)
  have first:K+(q-1)*(M-t)+(8*e+4)*z≤q*t:=by
    unfold cadence at U
    nlinarith only [U,D,T,Nat.zero_le ((q+(q-1))*h)]
  have last:q*t+(e+2)*h≤K+(q-1)*(M-t)+(8*e+6)*z:=by
    unfold cadence at A L
    nlinarith only [A,L,T,D,Y]
  have A₁:=Nat.mul_le_mul_left e high
  have A₂:=Nat.mul_le_mul_left (e+2) low
  rw [Nat.mul_sub] at A₂
  have G:(e+2)*(8*z)≤(e+2)*((M-t)/(q-1))+(e+2)*h:=by omega
  refine ⟨?_,by omega,?_⟩
  · nlinarith only [A₁,first,show 0<z by omega]
  nlinarith only [G,last,Nat.zero_le z]

end Torus.Duplex.Reflection
