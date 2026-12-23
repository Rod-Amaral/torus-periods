import TorusFiveArborOrbitRayBandMaximum
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}

open Digits Ovals Extension
variable {S T s u v e w:ℕ}


/-- A known successful cutoff can be moved to any level supported by the period. -/
theorem Period.trim (H:Period m h T) (hm:1<m) (Q:q.Prime) (hs:0<s)
    (F:h≤tau m (s*q^b)) (D:T.factorization q≤a):h≤tau m (s*q^a):=by
  apply H.descend hm (Nat.mul_pos hs (Nat.pow_pos Q.pos))
    (Nat.mul_pos hs (Nat.pow_pos Q.pos)) _ F
  apply (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans
  apply Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _)
  obtain ⟨j,_,hj⟩:=(Nat.dvd_prime_pow Q).mp (Nat.gcd_dvd_left (q^b) T)
  rw [hj]
  exact pow_dvd_pow _ (((Q.pow_dvd_iff_le_factorization H.1.ne').mp
    (hj ▸ Nat.gcd_dvd_right _ _)).trans D)

theorem restore_one (Q:q.Prime) (ha:0<a) (hr:0<r) (co:r.Coprime q)
    (hs:0<s) (Y:(r*s).Coprime q) (H:Period (r*q^a) (q^a*tau r s) T)
    (D:T.factorization q≤b):
    tau (r*q^a) (s*q^b)=q^a*tau r s:=by
  have K:=(Nat.one_lt_pow ha.ne' Q.one_lt).trans_le (Nat.le_mul_of_pos_left _ hr)
  have J:=(amplifies_ceiling Q hr ha co).up Q hr hs Y K le_rfl
  exact le_antisymm (amplify_bound Q hr hs Y _ _) (H.trim K Q hs J.ge D)

theorem arithmetic_amplification (Q:q.Prime) (ha:0<a) (hr:0<r) (co:r.Coprime q)
    (F:tau (q^a) (q^e)=2*q^a) (D:T.factorization q≤e+k)
    (H:∀u:ℕ,q^(k+1)<u → u≤2*r → Period (r*q^a) (q^a*u) T):
    Amplifies r q a (e+k):=by
  let _ : Fact q.Prime:=⟨Q⟩
  intro s G
  have V:=Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp G).1 (period_pos _)
  have Y:=divisor_coprime Q co G
  rcases le_or_gt (tau r s) (q^(k+1)) with U|U
  · exact Transfer.product r s a e k ha hr V Y U F
  exact restore_one Q ha hr co V Y (H _ U (tau_bound _ _)) D

theorem arithmetic_part (hm:1<m) (H:q∈m.primeFactors)
    (D:T.factorization q≤component m q+k)
    (W:∀u:ℕ,q^(k+1)<u → u≤2*ordCompl[q] m → Period m (ordProj[q] m*u) T):
    (exactFormula m).factorization q≤component m q+k:=by
  obtain ⟨Q,V,G⟩:=Nat.mem_primeFactors.mp H
  have R:=Nat.ordCompl_pos q G
  have A:=Q.factorization_pos_of_dvd G V
  have C:=(Nat.coprime_ordCompl Q G).symm
  have Y:ordCompl[q] m * ordProj[q] m=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m q)
  obtain ⟨B,L⟩:=formula_period m hm
  apply (amplification_iff Q R A C (by rwa [Y])
    (show IsPeriod _ (exactFormula m) by rw [Y];exact B.1) (by rwa [Y])).mp
  exact arithmetic_amplification Q A R C ((power_full_iff Q A).mpr le_rfl) D
    (by rwa [Y])

end Torus.Cutoff
