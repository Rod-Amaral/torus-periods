import TorusFiveArborOrbitRayReliefWindow
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


theorem val_bracket (Q:q.Prime) (O:2<q) (P:p.Prime) (H:12*q+4≤p):
    Nat.clog q (p+1)+1≤(exactFormula (2*q*p)).factorization q ∧
    (exactFormula (2*q*p)).factorization q≤Nat.clog q (2*(p+1))+1:=by
  obtain ⟨A,B⟩:=fixed_bracket P Q O H
  have hm:1<2*q*p:=one_lt_mul_of_lt_of_le (by omega) P.one_lt.le
  have hper:=(formula_period _ hm).1.1.1
  have :=P.pos
  have X:0<lower_product q p:=by unfold lower_product;positivity
  have Y:0<upper_product q p:=by unfold upper_product;positivity
  have V:=((Nat.factorization_le_iff_dvd X.ne' hper.ne').mpr A) q
  have W:=((Nat.factorization_le_iff_dvd hper.ne' Y.ne').mpr B) q
  rw [lower_product,val_tri P Q O (by omega)] at V
  rw [upper_product,val_tri P Q O (by omega)] at W
  exact ⟨V,W⟩

theorem upper_or_exception (Q:q.Prime) (O:17≤q) (P:p.Prime) (H:12*q+4≤p):
    (exactFormula (2*q*p)).factorization q=Nat.clog q (2*(p+1))+1 ∨
    ((exactFormula (2*q*p)).factorization q=Nat.clog q (p+1)+1 ∧
      Nat.clog q (2*(p+1))=Nat.clog q (p+1)+1 ∧
      q^Nat.clog q (p+1)<2*(p+1) ∧
      q*(2*(p+1)-q^Nat.clog q (p+1))<5*(p+1)):=by
  obtain ⟨A,B⟩:=val_bracket Q (by omega) P H
  have Y:=Nat.le_pow_clog Q.one_lt (p+1)
  have L:Nat.clog q (2*(p+1))≤Nat.clog q (p+1)+1:=by
    apply (Nat.clog_le_iff_le_pow Q.one_lt).mpr
    rw [pow_succ']
    exact Nat.mul_le_mul Q.two_le Y
  by_cases J:(exactFormula (2*q*p)).factorization q=Nat.clog q (2*(p+1))+1
  · exact Or.inl J
  have D:q^Nat.clog q (p+1)<2*(p+1):=by
    by_contra! h
    have :=(Nat.clog_le_iff_le_pow Q.one_lt).mpr h
    omega
  refine Or.inr ⟨by omega,by omega,D,?_⟩
  by_contra! V
  have :=odd_window Q O P H Y D.le V
  omega

end Torus.Duplex.Ridge.Palette
