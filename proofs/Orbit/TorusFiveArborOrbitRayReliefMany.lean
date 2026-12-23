import TorusFiveArborOrbitRayReliefFactor
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


theorem matched_prime (Q:q.Prime) (O:17≤q) (P:p.Prime)
    (J:inside (q*q^b) (2^(a+1)))
    (Y:8192*q+2048≤q^(b+1)/2) (I:q^(b+1)/2<p)
    (H:2048*q*(p-q^(b+1)/2)≤q^(b+1)/2):
    Relief q p a b:=by
  have K:2*(p+1)-q^(b+1)≤2*(p-q^(b+1)/2)+2:=by omega
  have V:=Nat.mul_le_mul_left q K
  rw [Nat.mul_add q,mul_left_comm q 2,mul_comm q 2] at V
  rw [mul_assoc 2048] at H
  refine ⟨P,Q,O,J,by omega,?_⟩
  rw [mul_assoc 256]
  omega

set_option maxRecDepth 8192 in
theorem relief_many (Q:q.Prime) (O:17≤q) (N:ℕ):
    ∃a b p:ℕ,N<p ∧ Relief q p a b:=by
  obtain ⟨L,F⟩:=short_prime (2048*q) (by omega)
  obtain ⟨a,b,G,J⟩:=match_power Q (by omega) (2*((N+L+8192*q+2048)+1))
  have B:q^b≤q^(b+1):=Nat.pow_le_pow_right Q.pos (by omega)
  have U:N+L+8192*q+2048≤q^(b+1)/2:= (Nat.le_div_iff_mul_le (by decide:0<2)).mpr (by rw [mul_comm _ 2];exact (Nat.mul_le_mul_left 2 (Nat.le_succ _)).trans (G.trans B))
  obtain ⟨p,P,I,H⟩:=F (q^(b+1)/2) (by omega)
  exact ⟨a,b,p,by omega,matched_prime Q O P J ((Nat.add_le_add_right (Nat.le_add_left _ (N+L)) _).trans U) I H⟩

end Torus.Duplex.Ridge.Palette
