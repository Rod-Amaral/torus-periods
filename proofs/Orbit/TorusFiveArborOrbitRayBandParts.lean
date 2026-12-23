import TorusFiveArborOrbitRayBandSpan
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}

open Digits Ovals Extension
variable {S T s u v e w:ℕ}


theorem compressed_part (P:p.Prime) (M:q∈m.primeFactors)
    (large:2*m<p) (L:Linear.Range q p)
    (F:Period (m*p) (m*(p+1)) T)
    (W:∀u:ℕ,q^(Nat.clog q (p+1))<u → u≤ordCompl[q] m*(p+1) →
      Period (m*p) (ordProj[q] m*u) T):
    (exactFormula (m*p)).factorization q≤T.factorization q:=by
  obtain ⟨Q,V,G⟩:=Nat.mem_primeFactors.mp M
  have B:=Nat.ordCompl_pos q G
  have A:=Q.factorization_pos_of_dvd G V
  have C:=(Nat.coprime_ordCompl Q G).symm
  have R:ordCompl[q] m*ordProj[q] m=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m q)
  have E:ordCompl[q] m*p*ordProj[q] m=m*p:=by rw [mul_right_comm,R]
  have qm:1<m:=Q.one_lt.trans_le (Nat.le_of_dvd (by omega) V)
  have X:=Nat.coprime_of_lt_prime G (by omega) P
  have Y:=C.mul_left (X.of_dvd_right V)
  have Z:=(X.of_dvd_right (Nat.ordCompl_dvd m q)).symm
  let k:=T.factorization q-component m q
  have J:=peak_floor P qm X (Nat.mem_primeFactors.mpr ⟨Q,V,G⟩) L F
  have D:component m q+k=T.factorization q:=by unfold k;omega
  have U:Nat.clog q (p+1)≤k+1:=by unfold k;omega
  have K:=qm.trans_le (Nat.le_mul_of_pos_right _ P.pos)
  have H:2*ordCompl[q] m≤q^(k+1):=by
    have :=Nat.le_of_dvd (by omega:0<m) (Nat.ordCompl_dvd m q)
    exact (by omega:2*ordCompl[q] m≤p+1).trans ((Nat.clog_le_iff_le_pow Q.one_lt).mp U)
  obtain ⟨B₁,B₂⟩:=formula_period _ K
  rw [←D]
  apply (amplification_iff Q (Nat.mul_pos B P.pos) A Y (by rwa [E])
    (show IsPeriod _ (exactFormula (m*p)) by rw [E];exact B₁.1) (by rwa [E])).mp
  apply mixed_tests Q A P B Y Z (by rwa [R]) H D.ge _
    ((power_full_iff Q A).mpr le_rfl)
  rw [E]
  exact fun u J₁=>W u ((Nat.pow_le_pow_right Q.pos U).trans_lt J₁)

end Torus.Cutoff
