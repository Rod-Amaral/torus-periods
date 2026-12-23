import TorusFiveArborOrbitRayShedTest
namespace Torus.Duplex.Ridge.Peel
open Digits Ovals Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l:ℕ}
variable {x y h g z K M N:ℕ}


def cadence (q:ℕ):=(2*q+1)*(q-1)-1
def cushion (q:ℕ):=8*(2*q+1)

theorem frequency (O:17≤q):
    q-1≤cadence q ∧ 0<cadence q ∧ 0<cushion q ∧ cadence q+1=(2*q+1)*(q-1):=by
  unfold cadence cushion
  have :=Nat.mul_le_mul_right (q-1) (show 2≤2*q+1 by omega)
  omega

theorem crosses (O:17≤q) (L:8*cadence q+8*N≤z)
    (I:cadence q*z≤q*M-K) (J:q*M-K<cadence q*(z+1))
    (W:(q-1)*z≤M) (H:cushion q*h≤z)
    (E:t=M-(q-1)*z+h):
    blocked q t (K+N) M ∧ K<q*t ∧ t≤M ∧ q*t+N<K+(q+1)*(M-t):=by
  obtain ⟨_,A,_,C⟩:=frequency O
  unfold cushion at H
  rw [mul_assoc] at H
  have R:=Nat.le_mul_of_pos_left h (show 0<2*q+1 by omega)
  have S:=Nat.le_mul_of_pos_left z (show 0<q-1 by omega)
  have V:M-t+h=(q-1)*z:=by omega
  have U:K+cadence q*z≤q*M:=by
    have :=Nat.mul_pos A (show 0<z by omega)
    omega
  have T:q*t+q*(M-t)=q*M:=by rw [←mul_add,Nat.add_sub_of_le (by omega:t≤M)]
  have D:(2*q+1)*(M-t)+(2*q+1)*h=cadence q*z+z:=by
    rw [←mul_add,V,←mul_assoc,←C,add_mul,one_mul]
  have F:q*M<K+cadence q*(z+1):=by omega
  have X:K+(q+1)*(M-t)+(2*q+1)*h+q*M=q*t+z+(K+cadence q*z):=by
    nlinarith only [T,D]
  have P:K+(q+1)*(M-t)≤q*t+z:=by omega
  have Q:q*t+N<K+(q+1)*(M-t):=by rw [mul_add,mul_one] at F;omega
  have Y:K<q*t:=by
    have :=Nat.le_mul_of_pos_left (M-t) (by omega:0<q)
    rw [add_mul,one_mul] at P
    omega
  refine ⟨?_,Y,by omega,Q⟩
  have G:=Nat.mul_le_mul_left (q-1) P
  have B:=Nat.mul_le_mul_left (q-1) (show 8*N≤z by omega)
  rw [mul_left_comm _ 8] at B
  unfold blocked
  rw [show K+N+(q+1)*(M-t)=(K+(q+1)*(M-t))+N by omega,mul_add _ _ N]
  rw [mul_add (q-1) (q*t)] at G
  omega

end Torus.Duplex.Ridge.Peel
