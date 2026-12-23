import TorusFiveArborOrbitRayReliefDrop
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


theorem matched_drop (Q:q.Prime) (O:257≤q) (P:p.Prime) (L:16*q+4≤p)
    (J:inside (q*q^b) (2^(a+1))) (D:q^(b+1)<2*(p+1))
    (U:4*q*(2*(p+1)-q^(b+1))≤3*(p+1)):
    (exactFormula (2*q*p)).factorization q=b+2 ∧
    Nat.clog q (2*(p+1))=b+2:=by
  unfold inside at J
  rw [←pow_succ' q b,pow_succ 2 a] at J
  rw [mul_assoc 4] at U
  have E:=Nat.mul_le_mul_right (2*(p+1)-q^(b+1)) O
  have T:=Nat.mul_le_mul_right (q^b) Q.two_le
  rw [←pow_succ'] at T
  have Y:p+1≤q^(b+1):=by omega
  have A:Nat.clog 2 (p+1)=a+1:=by
    apply le_antisymm
    · apply (Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr
      rw [pow_succ 2 a]
      omega
    by_contra! L
    have :=(Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mp (show Nat.clog 2 (p+1)≤a by omega)
    omega
  constructor
  · apply odd_drop Q (by omega) P (by omega) (by omega) Y D (by omega)
    · rw [A,Nat.add_sub_cancel]
      omega
    rw [A,pow_succ 2 a,mul_comm _ (q-1),Nat.sub_mul,one_mul]
    omega
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow Q.one_lt).mpr
    rw [pow_succ' q (b+1)]
    exact Nat.mul_le_mul Q.two_le Y
  by_contra! B
  exact D.not_ge ((Nat.clog_le_iff_le_pow Q.one_lt).mp (by omega))

end Torus.Duplex.Ridge.Palette
