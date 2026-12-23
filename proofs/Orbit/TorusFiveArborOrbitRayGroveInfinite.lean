import TorusFiveArborOrbitRayGroveIndex
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}


theorem many_heights (R:2≤r) (Q:q.Prime) (O:Ordered r) (Z:r<q) (A:0<a)
    (U:Ready r q) (N:ℕ):
    ∃p:ℕ,p.Prime ∧ N<p ∧ 2*(r*q^a)<p ∧ 12*q+4≤p ∧
      (exactFormula (r*q^a*p)).factorization q=
        (exactFormula (q^a)).factorization q+(Nat.clog q (p+1)-1) ∧
      Nat.clog q (r*(p+1))=Nat.clog q (p+1)+1:=by
  obtain ⟨L,F⟩:=short_prime (128*r*r*q^a) (by have :=Q.pos;positivity)
  obtain ⟨k,B,H⟩:=matching (by omega:0<r) (by omega:0<64*r) Q.pos
    (N+L+2*(r*q^a)+12*q+4+4096*r+2048)
  have D:q^k≤q^(k+1)/r:=by
    apply (Nat.le_div_iff_mul_le (by omega:0<r)).mpr
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ Z.le
  have K:=Nat.lt_pow_self (n:=k) Q.one_lt
  obtain ⟨p,P,Y,T⟩:=F (q^(k+1)/r) (by omega)
  obtain ⟨J,W⟩:=precision_prime R Y T
  have E:=Nat.add_sub_of_le J.le
  obtain ⟨V,G⟩:=many_index R Q O Z A P (by omega) (by omega) (by omega) E W U H
  refine ⟨p,P,by omega,by omega,by omega,?_,?_⟩
  · rw [V,G,Nat.add_sub_cancel]
    rfl
  rw [G]
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow Q.one_lt).mpr
    have X:=Nat.le_pow_clog Q.one_lt (p+1)
    rw [G] at X
    rw [pow_succ' q (k+1)]
    exact Nat.mul_le_mul Z.le X
  by_contra! h
  exact J.not_ge ((Nat.clog_le_iff_le_pow Q.one_lt).mp (by omega))

theorem unbounded_prime (R:2≤r) (O:Ordered r) (K:ℕ):
    ∃q:ℕ,q.Prime ∧ K<q ∧ r<q ∧ ∀a:ℕ,0<a → ∀N:ℕ,
    ∃p:ℕ,p.Prime ∧ N<p ∧ 2*(r*q^a)<p ∧ 12*q+4≤p ∧
      (exactFormula (r*q^a*p)).factorization q=
        (exactFormula (q^a)).factorization q+(Nat.clog q (p+1)-1) ∧
      Nat.clog q (r*(p+1))=Nat.clog q (p+1)+1:=by
  obtain ⟨q,G,Z,Q,U⟩:=ready_prime R K
  exact ⟨q,Q,G,Z,fun _ A=>many_heights R Q O Z A U⟩
end Torus.High
