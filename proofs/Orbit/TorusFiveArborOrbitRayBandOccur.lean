import TorusFiveArborOrbitRayUnbounded
import TorusFiveArborOrbitRayBandMaximum
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


theorem arithmetic (Q:q.Prime) (big:17≤q) (P:p.Prime) (H:Away q b a) (F:0<b)
    (lo:q^b<p) (V:2048*q*q*(p-q^b)≤q^b):EdgeData q p a b:=by
  obtain ⟨E,M,D,L,R⟩:=power_small big lo V
  have W:separation q p (missed q p b):=⟨by omega,Or.inr (by omega)⟩
  have Z:failAt q p a b:=by
    have :=power_floor big lo (missed q p b)
    unfold failAt
    have :=H.1
    omega
  have B:q*(p+1)≤2^(a+1):=by have :=H.2;omega
  exact ⟨P,Q,big,by omega,F,by omega,W,Z,R,B⟩

theorem spaced (Q:q.Prime) (big:17≤q) (k N:ℕ):
    ∃p a b:ℕ, N<p ∧ q^b+k<p ∧ EdgeData q p a b:=by
  obtain ⟨L,H⟩:=short_prime (8192*q*q) (by positivity)
  let m:=N+L+8192*q*q*k+1
  obtain ⟨b,a,B,V⟩:∃b a:ℕ,m≤b ∧ Away q b a:=by
    rcases away_pair Q (by omega) m with ⟨a,E⟩|⟨a,E⟩
    · exact ⟨m,a,le_rfl,E⟩
    exact ⟨m+1,a,by omega,E⟩
  have E:b<q^b:=Nat.lt_pow_self Q.one_lt
  unfold m at B
  obtain ⟨p,P,Y,D⟩:=H (q^b+k) (by omega)
  have T:2048*q*q*(p-q^b)≤q^b:=by
    have X:=Nat.le_mul_of_pos_left k (by positivity:0<8192*q*q)
    rw [show p-q^b=p-(q^b+k)+k by omega,Nat.mul_add]
    rw [show 8192*q*q=4*(2048*q*q) by ring,mul_assoc 4] at D
    rw [show 8192*q*q=4*(2048*q*q) by ring,mul_assoc 4] at B X
    omega
  exact ⟨p,a,b,by omega,Y,arithmetic Q big P V (by omega) (by omega) T⟩

theorem EdgeData.strong_gap (E:EdgeData q p a b) (R:2*k≤q):
    k*(p^2*upperLevel q p b)<ceiling q p a b:=by
  have P:=E.prime
  have :=E.qprime.pos
  have G:=Nat.mul_lt_mul_of_pos_left (rounded_two P.pos) E.qprime.pos
  have X:=Nat.mul_le_mul_right (2^Nat.clog 2 (p+1)) R
  rw [mul_left_comm q 2] at G
  rw [mul_assoc] at X
  have T:k*2^Nat.clog 2 (p+1)<2^(a+1):=by have :=E.room;omega
  rw [upperLevel,ceiling,mul_left_comm k (p^2),←mul_assoc k]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right T (by positivity)) (by have :=P.pos;positivity)


end Torus.Duplex.Ridge.Palette
