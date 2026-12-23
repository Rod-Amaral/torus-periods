import TorusFiveArborOrbitRayBlendRange
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


theorem BlendRange.data (F:BlendRange q p a b):BlendData q p a b:=by
  obtain ⟨Y,Z,V⟩:=F.bounds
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
  exact ⟨F.prime,Q,F.big,by omega,L,V,⟨_,W,H,by omega⟩,F.price,F.short⟩

theorem BlendRange.binary_length (F:BlendRange q p a b):
    Nat.clog 2 (q*(p+1))=a+2:=by
  have Y:=F.below
  have B:=F.data.base
  have :=F.size
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr
    rw [pow_succ 2 (a+1),pow_succ 2 a]
    rw [pow_succ 2 a] at Y this
    omega
  by_contra! h
  exact Y.not_ge ((Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mp
    (show Nat.clog 2 (q*(p+1))≤a+1 by omega))

theorem BlendRange.odd_length (F:BlendRange q p a b):
    Nat.clog q (2*(p+1))=b+1:=by
  have G:=F.bounds
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow F.qprime.one_lt).mpr
    rw [pow_succ']
    exact Nat.mul_le_mul F.qprime.two_le G.1
  by_contra! h
  have :=(Nat.clog_le_iff_le_pow F.qprime.one_lt).mp
    (show Nat.clog q (2*(p+1))≤b by omega)
  omega

def upper_product (q p:ℕ):=p^2*(2^(Nat.clog 2 (q*(p+1)))*q^(Nat.clog q (2*(p+1))+1))

theorem BlendRange.half (F:BlendRange q p a b):
    2*exactFormula (2*q*p)=upper_product q p:=by
  rw [upper_product,F.binary_length,F.odd_length,F.data.critical.1,ceiling]
  ring


end Torus.Duplex.Ridge.Palette
