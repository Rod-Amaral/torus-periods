import TorusFiveArborOrbitRayBlendMany
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


structure Relief (q p a b:ℕ):Prop where
  prime:p.Prime
  qprime:q.Prime
  big:17≤q
  ratio:inside (q*q^b) (2^(a+1))
  low:q^(b+1)<2*(p+1)
  room:256*q*(2*(p+1)-q^(b+1))+4096*q+512≤p

theorem Relief.bounds (F:Relief q p a b):
    q^b<p+1 ∧ p+1≤q^(b+1) ∧ 2^a+(2*(p+1)-q^(b+1))<p+1 ∧
    p+1+(2*(p+1)-q^(b+1))*q≤2^(a+1):=by
  have B:=F.ratio
  unfold inside at B
  rw [←pow_succ' q b,pow_succ 2 a] at B
  have D:=F.low
  have G:=F.room
  rw [mul_assoc 256] at G
  have :=Nat.le_mul_of_pos_left (2*(p+1)-q^(b+1)) F.qprime.pos
  have J:=Nat.mul_le_mul_right (q^b) F.qprime.two_le
  rw [←pow_succ'] at J
  rw [pow_succ 2 a,mul_comm _ q]
  omega

theorem Relief.dyadic (F:Relief q p a b):Nat.clog 2 (p+1)=a+1:=by
  obtain ⟨_,_,G,H⟩:=F.bounds
  apply le_antisymm ((Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr (by omega))
  by_contra! L
  have :=(Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mp (show Nat.clog 2 (p+1) ≤ a by omega)
  omega

theorem Relief.logarithms (F:Relief q p a b):
    Nat.clog q (p+1)=b+1 ∧ Nat.clog q (2*(p+1))=b+2:=by
  obtain ⟨V,Z,_⟩:=F.bounds
  have Q:=F.qprime
  constructor
  · apply le_antisymm ((Nat.clog_le_iff_le_pow Q.one_lt).mpr Z)
    by_contra! L
    exact V.not_ge ((Nat.clog_le_iff_le_pow Q.one_lt).mp (by omega))
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow Q.one_lt).mpr
    rw [pow_succ' q (b+1)]
    exact Nat.mul_le_mul Q.two_le Z
  by_contra! L
  exact F.low.not_ge ((Nat.clog_le_iff_le_pow Q.one_lt).mp (by omega))

end Torus.Duplex.Ridge.Palette
