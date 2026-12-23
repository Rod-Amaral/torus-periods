import TorusFiveArborOrbitRayBlendExact
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


/-- The arithmetic interval used to certify a reduction by one binary digit. -/
structure BlendRange (q p a b:ℕ):Prop where
  prime:p.Prime
  qprime:q.Prime
  big:17≤q
  below:2^(a+1)<q*(p+1)
  size:129*(q*(p+1)-2^(a+1)+8*q)+257≤p
  lo:21*2^(a+1)≤20*(q*q^b)
  hi:10*(q*q^b)≤11*2^(a+1)

theorem BlendRange.bounds (F:BlendRange q p a b):
    p+1≤q^b ∧ 10*q^b≤11*(p+1) ∧ p+1≤2^a:=by
  have P:=F.below
  have L:=F.lo
  have U:=F.hi
  have W:=F.size
  have R:=Nat.mul_le_mul_right (p+1) F.big
  have V:=F.qprime.pos
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ V
    omega
  · apply Nat.le_of_mul_le_mul_left _ V
    rw [mul_left_comm q 10,mul_left_comm q 11]
    omega
  rw [pow_succ 2 a] at P L U W
  omega

theorem BlendRange.price (F:BlendRange q p a b):
    p+1+(q-1)*(2*(p+1)-q^b)≤2^(a+1):=by
  obtain ⟨Y,Z,_⟩:=F.bounds
  have R:=Nat.mul_le_mul_right (p+1) F.big
  have W:=F.size
  have L:=F.lo
  have C:=F.below
  have V:=(Nat.mul_le_mul_left q (show q^b≤2*(p+1) by omega))
  rw [show (q-1)*(2*(p+1)-q^b)=q*(2*(p+1)-q^b)-(2*(p+1)-q^b) by
    rw [Nat.sub_mul,one_mul],Nat.mul_sub,mul_left_comm q 2]
  rw [mul_left_comm q 2] at V
  have G:=Nat.mul_le_mul_right (q^b-(p+1)) F.big
  rw [Nat.mul_sub q] at G
  have J:=Nat.mul_le_mul_left q Y
  omega

theorem BlendRange.short (F:BlendRange q p a b):Relay.check q p a b:=by
  obtain ⟨_,Z,_⟩:=F.bounds
  have :=F.big
  have B:packLoss q b (p+1)≤q^b-(p+1):=by
    unfold packLoss
    have H:=Nat.mul_le_mul_right (q^b-(p+1)) (show 2≤q-2 by omega)
    have E:=Nat.div_mul_le_self (2*(q^b-(p+1))) (q-2)
    by_contra! h
    have V:=Nat.mul_lt_mul_of_pos_right h (by omega:0<q-2)
    rw [mul_comm (q-2) (q^b-(p+1))] at H
    omega
  have G:5*(p+1)≤10*meetFloor q b (p+1):=by unfold meetFloor;omega
  have Y:=Nat.mul_le_mul_left (q-1) G
  rw [mul_left_comm _ 5,mul_left_comm _ 10,Nat.sub_mul,one_mul] at Y
  have P:=F.below
  rw [pow_succ 2 a] at P
  unfold Relay.check
  omega


end Torus.Duplex.Ridge.Palette
