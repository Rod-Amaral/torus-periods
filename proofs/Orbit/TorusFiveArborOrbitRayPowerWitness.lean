import TorusFiveArborOrbitRayPowerSmall
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

structure Witness (q p a b:ℕ):Prop where
  prime:p.Prime
  large:q<p
  peak:IsLeast {T:ℕ|0<T ∧ CrestPeriod q p T} (2^(Nat.clog 2 (p+1))*q^(b+2))
  least:IsLeast {M|SetPeriod (2*q*p) M} (p^2*(2^(a+1)*q^(b+2)))
  divides:∀M, SetPeriod (2*q*p) M → p^2*(2^(a+1)*q^(b+2))∣M
  ratio:q*(p^2*(2^(Nat.clog 2 (p+1))*q^(b+2)))<2*(p^2*(2^(a+1)*q^(b+2)))

theorem rounded_two (P:0<p):2^(Nat.clog 2 (p+1))<2*(p+1):=by
  have E:=Nat.clog_pos (by decide:1<2) (by omega:1<p+1)
  have V:2^(Nat.clog 2 (p+1)-1)<p+1:=by
    by_contra! h
    have :=(Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr h
    omega
  have T:=Nat.mul_lt_mul_of_pos_left V (by decide:0<2)
  rwa [←pow_succ',Nat.sub_add_cancel E] at T

theorem power_witness (Q:q.Prime) (big:17≤q) (P:p.Prime) (H:Away q b a) (F:0<b)
    (lo:q^b<p) (V:2048*q*q*(p-q^b)≤q^b):Witness q p a b:=by
  obtain ⟨E,M,D,L,R⟩:=power_small big lo V
  have W:separation q p (missed q p b):=⟨by omega,Or.inr (by omega)⟩
  have Z:failAt q p a b:=by
    have :=power_floor big lo (missed q p b)
    unfold failAt
    have :=H.1
    omega
  have B:q*(p+1)≤2^(a+1):=by have :=H.2;omega
  have Y:=power_least P Q big (by omega) F (by omega) W Z R B
  refine ⟨P,by omega,power_peak_least P Q (by omega) (by omega) (by omega) R,Y.1,Y.2,?_⟩
  have G:=Nat.mul_lt_mul_of_pos_left (rounded_two P.pos) Q.pos
  have J:q*2^Nat.clog 2 (p+1)<2*2^(a+1):=by
    rw [mul_left_comm q 2] at G
    omega
  rw [mul_left_comm q (p^2),mul_left_comm 2 (p^2),←mul_assoc q,←mul_assoc 2]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right J (Nat.pow_pos Q.pos)) (Nat.pow_pos P.pos)

end Torus.Duplex.Ridge.Palette
