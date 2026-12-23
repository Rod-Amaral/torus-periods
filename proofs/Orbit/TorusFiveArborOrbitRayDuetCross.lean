import TorusFiveArborOrbitRayDuetExact
namespace Torus.Duplex.Doubled
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]

open Torus.High Ridge Ridge.Palette
variable {K N M y x h g:ℕ}


variable {D z u v k f:ℕ}

def cadence (q:ℕ):=8*(q-1)*(q+(q-1))+12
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
    K+(q-1)*(M-t)+(M-t)/(q-1)+z<q*t ∧ t≤M ∧
    q*t≤K+((q-1)*(M-t)+2*((M-t)/(q-1))):=by
  have C:=cadence_size O
  have R:h≤z:=(Nat.le_mul_of_pos_left h C.2.2).trans H
  have B:=Nat.mul_le_mul_right z (show 8≤8*(q-1) by omega)
  have V:M-t=8*(q-1)*z-h:=by omega
  have U:K+cadence q*z≤q*M:=by
    have :=Nat.mul_pos C.2.1 (show 0<z by omega)
    omega
  have T: q*t+q*(M-t)=q*M:=by rw [←mul_add,Nat.add_sub_of_le (by omega:t≤M)]
  have D:(q+(q-1))*(M-t)+(q+(q-1))*h=(q+(q-1))*(8*(q-1)*z):=by
    rw [←mul_add];congr 1;omega
  have Y: (q+(q-1))*h≤z:=by
    apply le_trans _ H
    apply Nat.mul_le_mul_right
    unfold cushion
    nlinarith [show 1≤q-1 by omega]
  have A:q*M<K+cadence q*(z+1):=by omega
  have low:8*z-h≤(M-t)/(q-1):=by
    rw [Nat.le_div_iff_mul_le (by omega:0<q-1),Nat.sub_mul,show 8*z*(q-1)=8*(q-1)*z by ring]
    have :=Nat.le_mul_of_pos_right h (by omega:0<q-1)
    omega
  have high:(M-t)/(q-1)≤8*z:=by
    apply Nat.le_of_mul_le_mul_left _ (show 0<q-1 by omega)
    rw [show (q-1)*(8*z)=8*(q-1)*z by ring]
    exact (Nat.mul_div_le _ _).trans (by omega)
  have first:K+(q-1)*(M-t)+12*z≤q*t:=by
    unfold cadence at U
    nlinarith only [U,D,T,Nat.zero_le ((q+(q-1))*h)]
  have last:q*t≤K+(q-1)*(M-t)+14*z:=by
    unfold cadence at A L
    nlinarith only [A,L,T,D,Y]
  omega

end Torus.Duplex.Doubled
