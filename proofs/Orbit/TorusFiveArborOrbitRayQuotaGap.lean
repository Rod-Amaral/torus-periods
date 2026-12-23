import TorusFiveArborOrbitRayQuotaWindow
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem quota_project (R:2≤r) (Q:q.Prime) (Z:r.Coprime q) (_A:0<a):
    ordProj[q] (r*q^a)=q^a ∧ ordCompl[q] (r*q^a)=r:=by
  have B:¬q∣r:=Q.coprime_iff_not_dvd.mp Z.symm
  have E:(r*q^a).factorization q=a:=by
    rw [Nat.factorization_mul (by omega) (Nat.pow_pos Q.pos).ne',add_apply,
      Nat.factorization_eq_zero_of_not_dvd B,Nat.factorization_pow_self Q,zero_add]
  rw [E,Nat.mul_div_cancel _ (Nat.pow_pos Q.pos)]
  exact ⟨rfl,rfl⟩

theorem quota_gap (R:2≤r) (Q:q.Prime) (Z:r.Coprime q) (A:0<a)
    (P:p.Prime) (large:2*(r*q^a)<p) (range:12*q+4≤p) (base:12*r+4≤p)
    (E:(exactFormula (r*q^a*p)).factorization q≤target q a k)
    (W:q^(k+1)<r*(p+1)):
    q*exactFormula (r*q^a*p)∣hi (r*q^a) p ∧ 0<hi (r*q^a) p:=by
  have M:0<r*q^a:=Nat.mul_pos (by omega) (Nat.pow_pos Q.pos)
  have D:q∈(r*q^a).primeFactors:=Nat.mem_primeFactors.mpr
    ⟨Q,dvd_mul_of_dvd_right (dvd_pow_self _ A.ne') _,M.ne'⟩
  have Y:∀l∈(r*q^a).primeFactors,Linear.Range l p:=by
    intro l L
    obtain ⟨H,V,_⟩:=Nat.mem_primeFactors.mp L
    rcases H.dvd_mul.mp V with G|G
    · have :=Nat.le_of_dvd (show 0<r by omega) G
      by_cases C:l=2
      · exact Or.inl ⟨C,by omega⟩
      exact Or.inr (by omega)
    rw [(Nat.prime_dvd_prime_iff_eq H Q).mp (H.dvd_of_dvd_pow G)]
    exact Or.inr range
  have B:0<hi (r*q^a) p:=Nat.mul_pos (Nat.pow_pos P.pos)
    (prod_pos fun l H=>Nat.pow_pos (Nat.mem_primeFactors.mp H).1.pos)
  have J:q^(component (r*q^a) q+(Nat.clog q (ordCompl[q] (r*q^a)*(p+1))-1))∣hi (r*q^a) p:=
    dvd_mul_of_dvd_right (dvd_prod_of_mem _ D) _
  have K:=(Q.pow_dvd_iff_le_factorization B.ne').mp J
  obtain ⟨L,V⟩:=quota_project R Q Z A
  rw [V,component,L] at K
  obtain ⟨z,X⟩:=(sandwich M P large Y).2
  refine ⟨?_,B⟩
  have N:1<r*q^a*p:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ M)
  have T:=(formula_period _ N).1.1.1
  rw [X] at B K ⊢
  rw [Nat.factorization_mul T.ne' (Nat.pos_of_mul_pos_left B).ne',add_apply] at K
  have G:q∣z:=by
    by_contra U
    rw [Nat.factorization_eq_zero_of_not_dvd U] at K
    have J:k+1<Nat.clog q (r*(p+1)):=by
      by_contra! h
      exact W.not_ge ((Nat.clog_le_iff_le_pow Q.one_lt).mp h)
    unfold target at E
    omega
  rw [mul_comm q]
  exact Nat.mul_dvd_mul_left _ G
end Torus.High
