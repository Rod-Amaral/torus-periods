import TorusFiveArborOrbitRaySeamBoth
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}

open Torus.High
variable {D A K B N:ℕ}


theorem cutoff_span (O:17≤q):
    cutoffHigh q a b≤cutoff q a b+1+2*scraps q b (cutoff q a b+1):=by
  let C:=cutoff q a b
  let D:=scraps q b (C+1)
  have L:2^(a+1)+(q-1)*q^b<(C+1)*(2*q-1):=
    (Nat.div_lt_iff_lt_mul (by omega:0<2*q-1)).mp (Nat.lt_succ_self C)
  have H:=Nat.mul_le_mul_right D (show 4*(q-1)≤2*(2*q-1) by omega)
  rw [cutoffHigh]
  apply le_of_lt
  apply (Nat.div_lt_iff_lt_mul (by omega:0<2*q-1)).mpr
  change _+4*(q-1)*D<(C+1+2*D)*(2*q-1)
  rw [add_mul (C+1) (2*D),mul_comm (2*D),mul_left_comm _ 2,←mul_assoc 2]
  omega

theorem cutoff_relative (O:17≤q) (G:K<q*q^b) (E:K=2^(a+1)):
    (2*q-1)*(q-2)*(cutoffHigh q a b-cutoff q a b-1)<2*(q*q^b-K):=by
  subst K
  let C:=cutoff q a b
  let D:=scraps q b (C+1)
  have L:2^(a+1)+(q-1)*q^b<(C+1)*(2*q-1):=
    (Nat.div_lt_iff_lt_mul (by omega:0<2*q-1)).mp (Nat.lt_succ_self C)
  have V:(q-2)*D≤q^b-(C+1):=Nat.mul_div_le _ _
  have B:cutoffHigh q a b-C-1≤2*D:=by
    have :=cutoff_span (a:=a) (b:=b) O
    unfold D C;omega
  have H:(2*q-1)*(q^b-(C+1))<q*q^b-2^(a+1):=by
    rw [Nat.mul_sub,mul_comm _ (C+1),
      show (2*q-1)*q^b=q*q^b+(q-1)*q^b by rw [←add_mul];congr 1;omega]
    omega
  have Y:=Nat.mul_le_mul_left (2*q-1) V
  have R:=Nat.mul_le_mul_left ((2*q-1)*(q-2)) B
  rw [mul_left_comm _ 2] at R
  rw [←mul_assoc] at Y
  change (2*q-1)*(q-2)*(cutoffHigh q a b-C-1)<_
  omega

end Torus.Duplex.Ridge.Palette
