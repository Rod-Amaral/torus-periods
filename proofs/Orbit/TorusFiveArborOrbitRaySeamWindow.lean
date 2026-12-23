import TorusFiveArborOrbitRaySeamPowers
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}

open Torus.High
variable {D A K B N:ℕ}


theorem Window.close (W:Window q d K B):
    2048*q*(q*B-K)≤K ∧ q*B≤2*K:=by
  have H:=Nat.mul_le_mul_right (q*B-K) W.level
  have G:=W.upper
  rw [mul_assoc 4096] at H
  have Y:=Nat.le_mul_of_pos_left (q*B-K) (by have :=W.big;omega:0<q)
  rw [mul_assoc 2048]
  omega

theorem Window.profile (W:Window q d (2^(a+1)) (q^b)) (Q:q.Prime) (P:p.Prime)
    (H:2^(a+1)<q*(p+1)) (J:p+1≤q^b):SeamData q p a b:=by
  have G:=W.close.1
  have U:2048*(q*q^b-2^(a+1))<p+1:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=q)
    rw [mul_left_comm q 2048,←mul_assoc];omega
  have D:=W.gap
  have E:=Nat.mul_le_mul_left q J
  have C:=Nat.le_mul_of_pos_left (p+1) Q.pos
  refine ⟨P,Q,W.big,H,J,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ Q.pos
  rw [mul_left_comm q 10,mul_left_comm q 11]
  omega

theorem SeamData.first_side (F:SeamData q p a b)
    (X:8*(q*(p+1)-2^(a+1))≤q*q^b-2^(a+1)):
    exactFormula (2*q*p)=ceiling q p a b:=by
  apply F.can
  have Y:=Nat.mul_le_mul_right (q^b-(p+1)) F.big
  rw [Nat.sub_mul,one_mul,Nat.mul_sub]
  rw [Nat.mul_sub q] at Y
  have :=F.below
  omega

theorem SeamData.last_side (F:SeamData q p a b)
    (X:8*(q*q^b-q*(p+1))≤q*q^b-2^(a+1)):
    exactFormula (2*q*p)=2*ceiling q p a b:=by
  have :=F.below
  have :=F.big
  have S:scraps q b (p+1)≤q^b-(p+1):=Nat.div_le_self _ _
  have K:=Nat.mul_le_mul (Nat.sub_le q 1) (show q^b-(p+1)+4*scraps q b (p+1)≤
      5*(q^b-(p+1)) by omega)
  rw [mul_left_comm q 5,Nat.mul_sub q] at K
  apply F.cannot
  omega

end Torus.Duplex.Ridge.Palette
