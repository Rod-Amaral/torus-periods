import TorusFiveArborOrbitRayTwistMany
namespace Torus.Duplex.Twist
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p:ℕ}

open Torus.High Ridge Ridge.Palette
variable {K N M y x:ℕ}


theorem arbitrarily_far (N:ℕ):
    ∃a b p:ℕ,N<p ∧ SeamData 17 p a b ∧ cutoff 17 a b+N<p+1 ∧
      exactFormula (2*17*p)=p^2*(2^(a+1)*17^(b+2)) ∧
      2*exactFormula (2*17*p)=Palette.transition 17 p a b ∧
      exactFormula (2*17*p)≠Palette.transition 17 p a b:=by
  obtain ⟨a,b,S,C,F⟩:=many (N+1)
  have G:∃p∈S,cutoff 17 a b+N<p+1:=by
    by_contra! h
    have H:S⊆Ico (cutoff 17 a b) (cutoff 17 a b+N):=by
      intro p hp
      obtain ⟨_,Y,J,I,_⟩:=F p hp
      have :=(beyond Y I J).1
      have :=h p hp
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have X:=card_le_card H
    rw [Nat.card_Ico,C] at X
    omega
  obtain ⟨p,h,R⟩:=G
  obtain ⟨M,Y,J,I,T⟩:=F p h
  obtain ⟨_,Q,U⟩:=beyond Y I J
  exact ⟨a,b,p,by omega,Y,R,T,U,Q⟩

theorem beyond_linear (N:ℕ):
    ∃a b p:ℕ,N<p ∧ SeamData 17 p a b ∧
      2^(a+1)+16*(17^b-(p+1))+N<17*(p+1) ∧
      exactFormula (2*17*p)=p^2*(2^(a+1)*17^(b+2)):=by
  obtain ⟨a,b,p,H,F,R,T,_⟩:=arbitrarily_far N
  have B:=F.top
  have C:¬p+1-N≤cutoff 17 a b:=by omega
  rw [cutoff,Nat.le_div_iff_mul_le (by decide:0<2*17-1)] at C
  exact ⟨a,b,p,H,F,by omega,T⟩

end Torus.Duplex.Twist
