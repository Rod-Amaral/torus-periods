import TorusFiveArborOrbitRayPowerGap
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

theorem power_small (big:17≤q) (lo:q^b<p) (V:2048*q*q*(p-q^b)≤q^b):
    2048*q≤q^b ∧ 512*(q*missed q p b)≤q^b ∧ 512*missed q p b≤q^b ∧
    q*(p+1)≤q*q^b+missed q p b ∧ 2*(p+1)≤q^(b+1):=by
  have E:2048*q≤q^b:=by
    apply le_trans _ V
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega:0<p-q^b))
    exact Nat.le_mul_of_pos_right _ (by omega)
  have R:p+1-q^b≤2*(p-q^b):=by omega
  have H:512*(q*missed q p b)≤q^b:=by
    apply le_trans _ V
    unfold missed
    apply le_trans (Nat.mul_le_mul_left 512
      (Nat.mul_le_mul_left q (Nat.mul_le_mul_left (2*q) R)))
    exact le_of_eq (by ring)
  have U:512*missed q p b≤q^b:=
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega:0<q))).trans H
  have T:missed q p b=2*(q*(p+1-q^b)):=by rw [missed,mul_assoc]
  have C:=Nat.le_mul_of_pos_left (p+1-q^b) (by omega:0<q)
  refine ⟨E,H,U,?_,?_⟩
  · have F:=Nat.mul_le_mul_left q (show q^b≤p+1 by omega)
    rw [Nat.mul_sub] at T
    omega
  have M:=Nat.mul_le_mul_right (q^b) big
  rw [pow_succ']
  omega

theorem power_floor (big:17≤q) (lo:q^b<p) (d:ℕ):
    q*q^b≤p+1-d+(q-1)*meetFloor q b (p+1-d)+4*(q*d):=by
  have U:packLoss q b (p+1-d)≤d:=by
    unfold packLoss
    have H:=Nat.mul_le_mul_right d (show 2≤q-2 by omega)
    have E:=Nat.div_mul_le_self (2*(q^b-(p+1-d))) (q-2)
    by_contra! h
    have V:=Nat.mul_lt_mul_of_pos_right h (by omega:0<q-2)
    rw [mul_comm d] at V
    omega
  have B:q^b≤meetFloor q b (p+1-d)+4*d:=by unfold meetFloor;omega
  have M:=Nat.mul_le_mul_left (q-1) B
  rw [Nat.mul_add,show (q-1)*(4*d)=4*((q-1)*d) by ring] at M
  have R (u:ℕ):(q-1)*u+u=q*u:=by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
  have :=R d
  have :=R (q^b)
  omega

end Torus.Duplex.Ridge.Palette
