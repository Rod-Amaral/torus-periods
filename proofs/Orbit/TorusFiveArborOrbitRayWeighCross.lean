import TorusFiveArborOrbitRayWeighTest
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l:ℕ}
variable {x y h g z K M N:ℕ}


def cadence (q:ℕ):=2*q+2
def cushion (q:ℕ):=16*cadence q

theorem crosses (O:2<q) (L:16*cadence q+16*N≤z)
    (I:cadence q*z≤q*M-K) (J:q*M-K<cadence q*(z+1))
    (W:z≤M) (H:cushion q*h≤z)
    (E:t=M-z+h):
    K+(q+1)*(M-t)+N<q*t ∧ t≤M ∧
    q*t+N<K+(q-1)*(M-t+4*((M-t)/(q-2))):=by
  unfold cushion cadence at H
  unfold cadence at I J L
  have B:=(Nat.le_mul_of_pos_left h (show 0<2*q+2 by omega))
  rw [mul_assoc] at H
  have V:M-t=z-h:=by omega
  have U:K+(2*q+2)*z≤q*M:=by
    have :=Nat.mul_pos (show 0<2*q+2 by omega) (show 0<z by omega)
    omega
  have T:q*t+q*(M-t)=q*M:=by rw [←mul_add,Nat.add_sub_of_le (by omega:t≤M)]
  have D:(2*q+2)*(M-t)+(2*q+2)*h=(2*q+2)*z:=by rw [←mul_add];congr 1;omega
  have A:q*M<K+(2*q+2)*(z+1):=by omega
  have Z: M-t<(q-2)*((M-t)/(q-2)+1):=by
    rw [mul_comm (q-2)]
    exact (Nat.div_lt_iff_lt_mul (by omega:0<q-2)).mp (Nat.lt_succ_self _)
  have Y:q-1=q-2+1:=by omega
  have X:q=q-2+2:=by omega
  refine ⟨?_,by omega,?_⟩
  · have R:N<M-t:=by omega
    nlinarith only [U,T,D,R,Nat.zero_le ((2*q+2)*h)]
  have R:16*((2*q+2)*h)+16*(2*q+2)+16*N<4*(M-t):=by omega
  generalize q-1=f at Y ⊢
  generalize q-2=c at X Y A D R Z T ⊢
  subst f
  rw [X] at A T D R ⊢
  nlinarith only [A,T,D,Z,R,Nat.zero_le ((M-t)/c),Nat.zero_le c,Nat.zero_le N,Nat.zero_le h,Nat.zero_le (c*h)]

end Torus.Duplex.Ridge.Weighted
