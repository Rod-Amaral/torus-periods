import TorusFiveArborOrbitRaySeamWindow
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}

open Torus.High
variable {D A K B N:ℕ}


theorem Window.point (W:Window q d K B) (M:m≤q*B)
    (I:m/q<p) (V:1024*d*(p-m/q)≤m/q):
    m<q*(p+1) ∧ 16*(q*(p+1)-m)≤q*B-K:=by
  have P:=W.big
  have D:=W.level
  have Q:0<q:=by omega
  have J:=Nat.mul_div_le m q
  have R:m<q*p:=by
    rw [mul_comm q p]
    exact (Nat.div_lt_iff_lt_mul Q).mp I
  have E:=Nat.mul_le_mul_left q V
  rw [mul_left_comm q (1024*d),mul_assoc 1024,Nat.mul_sub q] at E
  have G:=W.close.2
  have H:=W.lower
  have Z:1024*(q*(p-m/q))≤2*(q*B-K):=by
    apply Nat.le_of_mul_le_mul_left _ (show 0<d by omega)
    rw [mul_left_comm d 1024,mul_left_comm d 2,Nat.mul_sub q]
    omega
  rw [Nat.mul_sub q] at Z
  have :=W.gap
  rw [mul_add,mul_one]
  omega

theorem Window.left (W:Window q d (2^(a+1)) (q^b)) (Q:q.Prime) (P:p.Prime)
    (I:2^(a+1)/q<p) (V:1024*d*(p-2^(a+1)/q)≤2^(a+1)/q):
    SeamData q p a b ∧ exactFormula (2*q*p)=ceiling q p a b ∧
       8*(q*(p+1)-2^(a+1))≤q*q^b-2^(a+1):=by
  have Z:=W.gap
  have :=W.big
  obtain ⟨H,U⟩:=W.point (by omega:2^(a+1)≤q*q^b) I V
  have R:=W.profile Q P H (Nat.le_of_mul_le_mul_left (by omega) Q.pos)
  exact ⟨R,R.first_side (by omega),by omega⟩

theorem Window.right (W:Window q d (2^(a+1)) (q^b)) (Q:q.Prime) (P:p.Prime)
    (E:m=2^(a+1)+15*(q*q^b-2^(a+1))/16)
    (I:m/q<p) (V:1024*d*(p-m/q)≤m/q):
    SeamData q p a b ∧ exactFormula (2*q*p)=2*ceiling q p a b ∧
       8*(q*q^b-q*(p+1))≤q*q^b-2^(a+1):=by
  have Z:=W.gap
  have :=W.big
  obtain ⟨H,U⟩:=W.point (by omega:m≤q*q^b) I V
  have R:=W.profile Q P (by omega) (Nat.le_of_mul_le_mul_left (by omega) Q.pos)
  exact ⟨R,R.last_side (by omega),by omega⟩

end Torus.Duplex.Ridge.Palette
