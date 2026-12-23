import TorusFiveArborOrbitRaySeamScraps
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}

open Torus.High
variable {D A K B N:ℕ}


structure SeamData (q p a b:ℕ):Prop where
  prime:p.Prime
  qprime:q.Prime
  big:17≤q
  below:2^(a+1)<q*(p+1)
  top:p+1≤q^b
  size:129*(q*(p+1)-2^(a+1)+8*q)+257≤p
  high:10*q^b≤11*(p+1)

theorem SeamData.base (F:SeamData q p a b):p+1≤2^a:=by
  have P:=F.below
  have W:=F.size
  have R:=Nat.mul_le_mul_right (p+1) F.big
  rw [pow_succ 2 a] at P W
  omega

theorem SeamData.gap (F:SeamData q p a b):
    0<b ∧ q^(b-1)+(q*(p+1)-2^(a+1))<p+1 ∧ Nat.clog q (p+1)=b:=by
  have Y:=F.top
  have Z:=F.high
  have W:=F.size
  have Q:=F.qprime
  have :=F.big
  have G:0<b:=by by_contra! h;rw [show b=0 by omega,pow_zero] at Y;omega
  have H:q^(b-1)+(q*(p+1)-2^(a+1))<p+1:=by
    have X:=Nat.mul_le_mul_right (q^(b-1)) F.big
    rw [←pow_succ',Nat.sub_add_cancel G] at X
    omega
  have L:Nat.clog q (p+1)=b:=by
    apply le_antisymm ((Nat.clog_le_iff_le_pow Q.one_lt).mpr Y)
    by_contra! h
    have :=(Nat.clog_le_iff_le_pow Q.one_lt).mp
      (show Nat.clog q (p+1)≤b-1 by omega)
    omega
  exact ⟨G,H,L⟩

theorem SeamData.large (F:SeamData q p a b):12*q+4≤p:=by
  have :=F.size
  omega

theorem SeamData.width (F:SeamData q p a b):1<2*q*p:=by
  have :=F.big
  exact one_lt_mul_of_lt_of_le (by omega) F.prime.one_lt.le

theorem SeamData.room (F:SeamData q p a b):q*(p+1)≤2^(a+1+1):=by
  have :=F.size
  have L:=F.base
  rw [pow_succ 2 (a+1),pow_succ 2 a]
  rw [pow_succ 2 a] at this
  omega

theorem SeamData.short (F:SeamData q p a b):Relay.check q p a b:=by
  have Z:=F.high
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
