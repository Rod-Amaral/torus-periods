import TorusFiveArborOrbitRaySignalReturn
namespace Torus.Indicator
open Finset
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem transfer (Q:q.Prime) (ha:0<a) (hr:0<r) (co:r.Coprime q)
    (H:Repeats (r*q^a) T) (B:Prior (r*q^a) T):Amplifies r q a (T.factorization q):=by
  intro s G
  let n:=s*q^(T.factorization q)
  have V:=Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp G).1 (period_pos _)
  have N:0<n:=Nat.mul_pos V (Nat.pow_pos Q.pos)
  have Y:=divisor_coprime Q co G
  have K:=(Nat.one_lt_pow ha.ne' Q.one_lt).trans_le (Nat.le_mul_of_pos_left _ hr)
  let e:=Nat.clog q (2*r)+cost q a
  obtain ⟨k,X⟩:=revisit Q V H.1 e
  have J:= (amplifies_ceiling Q hr ha co).up Q hr V Y K le_rfl
  have D: q^a*tau r s≤tau (r*q^a) (n+T*k):=
    J.ge.trans (mono_height K (Nat.mul_pos V (Nat.pow_pos Q.pos)) X)
  have F:tau r (n+T*k)=tau r s:=by
    rw [(B r (q^a) hr (Nat.one_lt_pow ha.ne' Q.one_lt) (co.pow_right _) rfl).multiple N k]
    exact strip _ _ _ hr V (Nat.pow_pos Q.pos) (Y.pow_right _)
  have L:Saturated (r*q^a) (n+T*k):=by
    refine ⟨q,a,r,Q,ha,hr,co,rfl,le_antisymm (projection Q hr (Nat.add_pos_left N _) _) ?_⟩
    rwa [F]
  have Z:=(H.shift N k).mp L
  exact le_antisymm (amplify_bound Q hr V Y _ _) (D.trans (B.return_le N Z k))

theorem recover_prior (hm:1<m) (H:Repeats m T) (B:Prior m T):SetPeriod m T:=by
  apply Cutoff.from_parts hm H.1
  intro q G
  obtain ⟨Q,D,U⟩:=Nat.mem_primeFactors.mp G
  have R:=Nat.ordCompl_pos q U
  have A:=Q.factorization_pos_of_dvd U D
  have C:=(Nat.coprime_ordCompl Q U).symm
  have Y:ordCompl[q] m * ordProj[q] m=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m q)
  obtain ⟨K,L⟩:=formula_period m hm
  apply (amplification_iff Q R A C (by rwa [Y])
    (show IsPeriod _ (exactFormula m) by rw [Y];exact K.1) (by rwa [Y])).mp
  exact transfer Q A R C (by rwa [Y]) (by rwa [Y])

end Torus.Indicator
