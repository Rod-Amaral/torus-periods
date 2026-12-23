import TorusFiveArborOrbitRaySeamExact
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}

open Torus.High
variable {D A K B N:ℕ}


def cutoff (q a b:ℕ):=(2^(a+1)+(q-1)*q^b)/(2*q-1)
def cutoffHigh (q a b:ℕ):=
  (2^(a+1)+(q-1)*q^b+4*(q-1)*scraps q b (cutoff q a b+1))/(2*q-1)

theorem SeamData.low_iff (F:SeamData q p a b):
    p+1≤cutoff q a b ↔ q*(p+1)≤2^(a+1)+(q-1)*(q^b-(p+1)):=by
  have :=F.big
  rw [cutoff,Nat.le_div_iff_mul_le (by omega:0<2*q-1),mul_comm (p+1),
    show 2*q-1=q+(q-1) by omega,add_mul,Nat.mul_sub]
  have :=Nat.mul_le_mul_left (q-1) F.top
  omega

theorem SeamData.before (F:SeamData q p a b) (H:p+1≤cutoff q a b):
    exactFormula (2*q*p)=ceiling q p a b:=F.can (F.low_iff.mp H)

theorem cutoff_order (_Q:17≤q):cutoff q a b≤cutoffHigh q a b:=by
  unfold cutoffHigh
  exact Nat.div_le_div_right (Nat.le_add_right ..)

theorem SeamData.after (F:SeamData q p a b) (H:cutoffHigh q a b<p+1):
    exactFormula (2*q*p)=2*ceiling q p a b:=by
  have :=F.big
  have G:=lt_of_le_of_lt (cutoff_order F.big) H
  have S:scraps q b (p+1)≤scraps q b (cutoff q a b+1):=
    Nat.div_le_div_right (by omega)
  have D:=Nat.mul_le_mul_left (4*(q-1)) S
  apply F.cannot
  rw [cutoffHigh,Nat.div_lt_iff_lt_mul (by omega:0<2*q-1),mul_comm (p+1),
    show 2*q-1=q+(q-1) by omega,add_mul] at H
  rw [mul_add (q-1),Nat.mul_sub,mul_left_comm _ 4,←mul_assoc 4]
  have :=Nat.mul_le_mul_left (q-1) F.top
  omega

theorem SeamData.ordered (F:SeamData q p a b) (G:SeamData q r a b)
    (H:p≤r) (C:exactFormula (2*q*r)=ceiling q r a b):
    exactFormula (2*q*p)=ceiling q p a b:=
  F.selection.mpr ((G.selection.mp C).mono (by omega))

end Torus.Duplex.Ridge.Palette
