import TorusFiveArborOrbitRaySeamBinary
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}

open Torus.High
variable {D A K B N:ℕ}


theorem Window.separate (Q:q.Prime) (O:17≤q) (N:ℕ):
    ∃a b:ℕ,∃S T:Finset ℕ,S.card=N ∧ T.card=N ∧
      (∀p∈S,SeamData q p a b ∧ 2*exactFormula (2*q*p)=upper_product q p) ∧
      (∀p∈T,SeamData q p a b ∧ exactFormula (2*q*p)=upper_product q p) ∧
      ∀p∈S,∀r∈T,N≤p ∧ p<r ∧ N*(r-p)≤p ∧
        Nat.clog 2 (p+1)=Nat.clog 2 (r+1) ∧
        Nat.clog q (p+1)=Nat.clog q (r+1) ∧
        Nat.clog 2 (q*(p+1))=Nat.clog 2 (q*(r+1)) ∧
        Nat.clog q (2*(p+1))=Nat.clog q (2*(r+1)):=by
  obtain ⟨a,b,W,G,S,T,A,B,U,V⟩:=Window.intervals Q O
    (by omega:4096*q≤4096*q+4*N+4) N
  refine ⟨a,b,S,T,A,B,?_,?_,?_⟩
  · intro p h
    obtain ⟨F,L,_⟩:=U p h
    exact ⟨F,by rw [L,F.product]⟩
  · intro p h
    obtain ⟨F,L,_⟩:=V p h
    exact ⟨F,L.trans F.product.symm⟩
  intro p h r e
  obtain ⟨F,_,X⟩:=U p h
  obtain ⟨I,_,Y⟩:=V r e
  have P:=F.below
  have M:N≤p:=Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left
    (show q*N<q*(p+1) by rw [mul_comm q N];omega))
  have J:p<r:=by
    have :=W.gap
    have D:q*(p+1)<q*(r+1):=by omega
    exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left D)
  have R:=W.ratio F I
  have D:=Nat.mul_le_mul_right (r-p) (show 4*N≤4096*q+4*N+4 by omega)
  rw [mul_assoc 4] at D
  have K:=F.prime.one_lt
  exact ⟨by omega,J,by omega,(W.binary_length F).trans (W.binary_length I).symm,
    F.gap.2.2.trans I.gap.2.2.symm,F.binary_length.trans I.binary_length.symm,
    F.odd_length.trans I.odd_length.symm⟩

end Torus.Duplex.Ridge.Palette
