import TorusFiveArborOrbitRayCastleSlice
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}


noncomputable def target (q a k:ℕ):=(exactFormula (q^a)).factorization q+k

theorem stage (Q:q.Prime) (A:0<a) (P:p.Prime) (R:0<r)
    (qr:(r*p).Coprime q) (pr:r.Coprime p)
    (large:2*(r*q^a)<p) (count:2*r≤q^(k+1)):
    (exactFormula (r*q^a*p)).factorization q≤target q a k ↔
    ∀s:ℕ,0<s → (r*s).Coprime p → (r*p*s).Coprime q → q^(k+1)<tau (r*p) (s*p) →
      q^a*tau (r*p) (s*p)≤tau (r*q^a*p) (s*p*q^(target q a k)):=by
  have B:=Nat.mul_pos R P.pos
  have H:=(Nat.one_lt_pow A.ne' Q.one_lt).trans_le (Nat.le_mul_of_pos_left _ B)
  rw [mul_right_comm r (q^a)]
  obtain ⟨le,small⟩:=formula_period _ H
  rw [←amplification_iff Q B A qr H le.1 small]
  constructor
  · intro E s N _ S _
    have c:=(qr.of_dvd_left (dvd_mul_left ..))
    have h:=S.mul_left c
    rw [mul_assoc (r*p)] at h
    exact (E.up Q B (Nat.mul_pos N P.pos) h H (le_refl _)).ge
  intro E s hd
  have ps:=Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (period_pos _)
  have cq:=divisor_coprime Q qr hd
  let t:=ordCompl[p] s
  have ht:0<t:=Nat.ordCompl_pos p ps.ne'
  have ct:=cq.of_dvd_left (Nat.mul_dvd_mul_left (r*p) (Nat.ordCompl_dvd s p))
  have cp:=pr.mul_left (Nat.coprime_ordCompl P ps.ne').symm
  have eq:t*p^(s.factorization p)=s:=Nat.div_mul_cancel (Nat.ordProj_dvd s p)
  have W:=slice Q A P R ht ct cp large count (b:=(exactFormula (q^a)).factorization q)
    (E t ht cp ct) ((power_full_iff Q A).mpr le_rfl) (s.factorization p)
  rwa [eq] at W
end Torus.High
