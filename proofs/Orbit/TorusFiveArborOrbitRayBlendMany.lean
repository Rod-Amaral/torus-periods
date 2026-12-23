import TorusFiveArborOrbitRaySmallPrime
import TorusFiveArborOrbitRayBlendPower
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


theorem match_bound {N:ℕ} (Q:0<q) (M:2*(N+1)≤q^b)
    (J:inside (q*q^b) (2^(a+1))):N≤2^(a+1)/q:=by
  apply (Nat.le_div_iff_mul_le Q).mpr
  have B:=Nat.mul_le_mul_left q M
  rw [mul_left_comm q 2,mul_add,mul_one,mul_comm q N] at B
  have :=J.2
  omega

theorem at_prime (Q:q.Prime) (O:17≤q) (P:p.Prime)
    (J:inside (q*q^b) (2^(a+1)))
    (Y:4096*q+512≤2^(a+1)/q) (I:2^(a+1)/q<p)
    (H:1024*q*(p-2^(a+1)/q)≤2^(a+1)/q):
    BlendRange q p a b:=by
  have U:=Nat.mul_div_le (2^(a+1)) q
  have B:2^(a+1)<q*p:=by
    rw [mul_comm q p]
    exact (Nat.div_lt_iff_lt_mul Q.pos).mp I
  rw [mul_assoc 1024,Nat.mul_sub] at H
  refine ⟨P,Q,O,?_,?_,J.1,J.2⟩
  · rw [mul_add q p,mul_one];omega
  rw [mul_add q p,mul_one];omega

theorem blend_many (Q:q.Prime) (O:17≤q) (N:ℕ):
    ∃a b p:ℕ,N<p ∧ BlendRange q p a b:=by
  obtain ⟨L,F⟩:=short_prime (1024*q) (by omega)
  obtain ⟨a,b,G,J⟩:=match_power Q (by omega) (2*((N+L+4096*q+512)+1))
  have U:=match_bound Q.pos G J
  obtain ⟨p,P,I,H⟩:=F (2^(a+1)/q) (by omega)
  have Y:4096*q+512≤2^(a+1)/q:=le_trans (Nat.add_le_add_right (Nat.le_add_left _ (N+L)) _) U
  exact ⟨a,b,p,by omega,at_prime Q O P J Y I H⟩

theorem half_infinitely (Q:q.Prime) (O:17≤q) (N:ℕ):
    ∃p:ℕ,N<p ∧ p.Prime ∧ 12*q+4≤p ∧
      2*exactFormula (2*q*p)=upper_product q p ∧
      IsLeast {r|Cutoff.Period (2*q*p) (2*q*(p+1)) r} (exactFormula (2*q*p)):=by
  obtain ⟨a,b,p,V,B⟩:=blend_many Q O N
  refine ⟨p,V,B.prime,B.data.large,B.half,?_⟩
  rw [B.data.critical.1]
  exact B.data.critical.2.1


end Torus.Duplex.Ridge.Palette
