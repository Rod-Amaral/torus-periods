import TorusFiveArborOrbitRaySeamPoints
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}

open Torus.High
variable {D A K B N:ℕ}


theorem Window.intervals (Q:q.Prime) (O:17≤q) (D:4096*q≤d) (N:ℕ):
    ∃a b:ℕ,Window q d (2^(a+1)) (q^b) ∧ N*q≤2^(a+1) ∧
      ∃S T:Finset ℕ,S.card=N ∧ T.card=N ∧
      (∀p∈S,SeamData q p a b ∧ exactFormula (2*q*p)=ceiling q p a b ∧
        8*(q*(p+1)-2^(a+1))≤q*q^b-2^(a+1)) ∧
      (∀p∈T,SeamData q p a b ∧ exactFormula (2*q*p)=2*ceiling q p a b ∧
        8*(q*q^b-q*(p+1))≤q*q^b-2^(a+1)):=by
  obtain ⟨L,F⟩:=many_short_primes N (1024*d) (by omega)
  obtain ⟨a,b,G,W⟩:=tilt_windows Q O D (N*q+L*q)
  let m:=2^(a+1)+15*(q*q^b-2^(a+1))/16
  have H:L≤2^(a+1)/q:=(Nat.le_div_iff_mul_le Q.pos).mpr (by omega)
  have V:L≤m/q:=(Nat.le_div_iff_mul_le Q.pos).mpr (by unfold m;omega)
  obtain ⟨S,A,R⟩:=F _ H
  obtain ⟨T,B,J⟩:=F _ V
  refine ⟨a,b,W,by omega,S,T,A,B,?_,?_⟩
  · intro p hp
    obtain ⟨P,I,U⟩:=R p hp
    exact W.left Q P I U
  intro p hp
  obtain ⟨P,I,U⟩:=J p hp
  exact W.right Q P rfl I U

theorem SeamData.binary_length (F:SeamData q p a b):
    Nat.clog 2 (q*(p+1))=a+2:=by
  have Y:=F.below
  have B:=F.base
  have :=F.size
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr
    rw [pow_succ 2 (a+1),pow_succ 2 a]
    rw [pow_succ 2 a] at Y this
    omega
  by_contra! h
  exact Y.not_ge ((Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mp
    (show Nat.clog 2 (q*(p+1))≤a+1 by omega))

theorem SeamData.odd_length (F:SeamData q p a b):
    Nat.clog q (2*(p+1))=b+1:=by
  have G:=F.top
  have :=F.high
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow F.qprime.one_lt).mpr
    rw [pow_succ']
    exact Nat.mul_le_mul F.qprime.two_le G
  by_contra! h
  have :=(Nat.clog_le_iff_le_pow F.qprime.one_lt).mp
    (show Nat.clog q (2*(p+1))≤b by omega)
  omega


theorem SeamData.product (F:SeamData q p a b):
    upper_product q p=2*ceiling q p a b:=by
  rw [upper_product,F.binary_length,F.odd_length,ceiling]
  ring

end Torus.Duplex.Ridge.Palette
