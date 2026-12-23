import TorusFiveArborOrbitRayBandOccur
import TorusFiveArborOrbitRayReliefMany
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


theorem choices (Q:q.Prime) (O:17≤q) (N:ℕ):
    (∃p:ℕ,N<p ∧ p.Prime ∧ 12*q+4≤p ∧ exactFormula (2*q*p)=upper_product q p) ∧
    (∃p:ℕ,N<p ∧ p.Prime ∧ 12*q+4≤p ∧ 2*exactFormula (2*q*p)=upper_product q p) ∧
    (∃p:ℕ,N<p ∧ p.Prime ∧ 12*q+4≤p ∧ q*exactFormula (2*q*p)∣upper_product q p ∧
      (upper_product q p).factorization q=(exactFormula (2*q*p)).factorization q+1):=by
  obtain ⟨p,a,b,T,_,E⟩:=spaced Q O 0 N
  obtain ⟨r,G,P,H,L,_⟩:=half_infinitely Q O N
  obtain ⟨_,_,u,V,W⟩:=relief_many Q O N
  exact ⟨⟨p,T,E.prime,E.large,E.tight⟩,⟨r,G,P,H,L⟩,⟨u,V,W.prime,W.large,W.saved⟩⟩

theorem unbounded_product_gap (k:ℕ):
    ∃q:ℕ,q.Prime ∧ 17≤q ∧ ∀N:ℕ,∃p:ℕ,p.Prime ∧ N<p ∧ 12*q+4≤p ∧
      Squarefree (2*q*p) ∧ (2*q*p).primeFactors.card=3 ∧
      IsLeast {r|SetPeriod (2*q*p) r} (exactFormula (2*q*p)) ∧
      k*exactFormula (2*q*p)<upper_product q p ∧ q*exactFormula (2*q*p)∣upper_product q p:=by
  obtain ⟨q,R,Q⟩:=Nat.exists_infinite_primes (17+k)
  have J:17≤q:=by omega
  refine ⟨q,Q,J,fun N=>?_⟩
  obtain ⟨_,_,p,V,F⟩:=relief_many Q J N
  have P:=F.prime
  have :=F.large
  have B:=three_primes Q J P (by omega)
  have T:1<2*q*p:=one_lt_mul_of_lt_of_le (by omega) P.one_lt.le
  have Y:=Nat.mul_lt_mul_of_pos_right (show k<q by omega) (formula_period _ T).1.1.1
  have X:0<upper_product q p:=by unfold upper_product;have :=P.pos;positivity
  exact ⟨p,P,V,F.large,B.1,B.2,(all_widths _ T).1,Y.trans_le (Nat.le_of_dvd X F.saved.1),F.saved.1⟩

end Torus.Duplex.Ridge.Palette
