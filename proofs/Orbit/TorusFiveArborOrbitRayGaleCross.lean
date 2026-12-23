import TorusFiveArborOrbitRayGalePeriod
namespace Torus.Duplex.Ridge.Gale
open Halo (cadence cushion blocked)
open Digits Ovals Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l R h s K M N:ℕ} [Fact q.Prime]

variable {x y g z e f:ℕ}


omit [Fact q.Prime] in
theorem frequency (O:17≤q) (B:e+2≤2*q):
    q-1≤cadence q e ∧ 0<cadence q e ∧ 0<cushion q ∧ cadence q e+(e+1)=(2*q+1)*(q-1):=by
  unfold cadence cushion
  have :=Nat.mul_le_mul_right (q-1) (show 4≤2*q+1 by omega)
  omega

omit [Fact q.Prime] in
theorem crosses (O:17≤q) (B:e+2≤2*q) (L:8*cadence q e+8*N≤z)
    (I:cadence q e*z≤q*M-K) (J:q*M-K<cadence q e*(z+1))
    (W:(q-1)*z≤M) (H:cushion q*f≤z)
    (E:t=M-(q-1)*z+f):
    blocked q (e+2) t (K+N) M ∧ K<q*t ∧ t≤M ∧
    (q-1)*(q*t+N)+e*(M-t)<(q-1)*(K+(q+1)*(M-t)):=by
  obtain ⟨_,A,_,C⟩:=frequency O B
  unfold cushion at H
  rw [mul_assoc] at H
  have R:=Nat.le_mul_of_pos_left f (show 0<2*q+1 by omega)
  have S:=Nat.le_mul_of_pos_left z (show 0<q-1 by omega)
  have V:M-t+f=(q-1)*z:=by omega
  have U:K+cadence q e*z≤q*M:=by
    have :=Nat.mul_pos A (show 0<z by omega)
    omega
  have T:q*t+q*(M-t)=q*M:=by rw [←mul_add,Nat.add_sub_of_le (by omega:t≤M)]
  have D:(2*q+1)*(M-t)+(2*q+1)*f=cadence q e*z+(e+1)*z:=by
    rw [←mul_add,V,←mul_assoc,←C,add_mul]
  have F:q*M<K+cadence q e*(z+1):=by omega
  have X:K+(q+1)*(M-t)+(2*q+1)*f+q*M=q*t+(e+1)*z+(K+cadence q e*z):=by
    nlinarith only [T,D]
  have P:K+(q+1)*(M-t)≤q*t+(e+1)*z:=by omega
  have Q:q*t+N+e*z<K+(q+1)*(M-t):=by
    rw [mul_add,mul_one] at F
    rw [add_mul e,one_mul] at X
    omega
  have Y:K<q*t:=by
    have :=Nat.mul_le_mul_right z (show e+1≤3*(q-1) by omega)
    have Z:=Nat.mul_le_mul_right (M-t) O
    have U:=Nat.mul_le_mul_right z (by omega:16≤q-1)
    rw [mul_assoc] at this
    rw [add_mul q,one_mul] at P
    omega
  refine ⟨?_,Y,by omega,?_⟩
  · have Z:=Nat.mul_le_mul_left (q-1) (show 8*N≤z by omega)
    rw [mul_left_comm _ 8] at Z
    unfold blocked
    have U₁:=Nat.mul_le_mul_right f (show e+2≤2*q+1 by omega)
    have U₂:=congrArg (fun m=>(e+2)*m) V
    have U₃:=Nat.mul_le_mul_left (q-1) P
    nlinarith only [U₁,U₂,U₃,H,S,Z,show 0<z by omega]
  have D₁:=Nat.mul_lt_mul_of_pos_left Q (show 0<q-1 by omega)
  have D₂:=Nat.mul_le_mul_left e (show M-t≤(q-1)*z by omega)
  nlinarith only [D₁,D₂]

end Torus.Duplex.Ridge.Gale
