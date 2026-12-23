import TorusFiveArborOrbitRayWeighRaise
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l:ℕ}
variable {x y h g z K M N:ℕ}


def ceilingCut (q a b:ℕ):=(2^(a+1)+(q+1)*q^b)/(2*q+1)

theorem above (F:SeamData q p a b) (H:ceilingCut q a b<p+1):
    exactFormula (2*q*p)=2*Palette.ceiling q p a b:=by
  rw [ceilingCut,Nat.div_lt_iff_lt_mul (by omega:0<2*q+1),
    mul_comm (p+1),show 2*q+1=q+(q+1) by omega,add_mul q (q+1)] at H
  have C:=Nat.mul_le_mul_left (q+1) F.top
  apply F.bounds.resolve_left
  intro U
  have V:=must F U
  rw [Nat.mul_sub] at V
  omega

theorem relative (O:17≤q) (G:2^(a+1)<q*q^b):
    (2*q-1)*(2*q+1)*(ceilingCut q a b-cutoff q a b-1)<2*(q*q^b-2^(a+1)):=by
  let C:=cutoff q a b
  let D:=ceilingCut q a b
  have L:2^(a+1)+(q-1)*q^b<(C+1)*(2*q-1):=
    (Nat.div_lt_iff_lt_mul (by omega:0<2*q-1)).mp (Nat.lt_succ_self C)
  have H:D*(2*q+1)≤2^(a+1)+(q+1)*q^b:=Nat.div_mul_le_self _ _
  change (2*q-1)*(2*q+1)*(D-C-1)<_
  by_cases Z:D≤C+1
  · rw [show D-C-1=0 by omega,mul_zero];omega
  have E:(2*q-1)*(2*q+1)*(D-C-1)+((2*q-1)*(2*q+1)*(C+1)+2*2^(a+1))<2*q*q^b+
      (2*q-1)*(2*q+1)*(C+1):=by
    have V:=Nat.mul_lt_mul_of_pos_left L (show 0<2*q+1 by omega)
    have W:=Nat.mul_le_mul_left (2*q-1) H
    rw [←add_assoc,←mul_add,show D-C-1+(C+1)=D by omega]
    have Y:q-1+1=q:=by omega
    generalize q-1=f at V Y
    rw [show 2*q-1=q+f by omega] at V W ⊢
    rw [←Y] at V W ⊢
    nlinarith only [V,W]
  rw [mul_assoc 2 q] at E
  omega
end Torus.Duplex.Ridge.Weighted
