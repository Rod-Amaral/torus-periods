import TorusFiveArborOrbitRayBandForce
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}

open Digits Ovals Extension
variable {S T s u v e w:ℕ}


theorem clog_margin (Q:q.Prime) (U:1<u) (D:q*u<p+1):
    Nat.clog q u<Nat.clog q (p+1):=by
  by_contra! R
  have K:=Nat.clog_pos Q.one_lt U
  have L:q^(Nat.clog q u-1)<u:=by
    by_contra! H
    have :=(Nat.clog_le_iff_le_pow Q.one_lt).mpr H
    omega
  have X:=Nat.mul_lt_mul_of_pos_left L Q.pos
  rw [←pow_succ',Nat.sub_add_cancel K] at X
  have :=(Nat.clog_le_iff_le_pow Q.one_lt).mp R
  omega

theorem height_below (P:p.Prime) (hm:1<m) (large:2*m<p)
    (M:q∈m.primeFactors) (L:Linear.Range q p):
    tau (m*p) (exactFormula m*p)<m*(p+1):=by
  by_contra! U
  obtain ⟨Q,D,H⟩:=Nat.mem_primeFactors.mp M
  have V:=(formula_period _ hm).1.1.1
  have B:p.Coprime (exactFormula m):=by
    apply P.coprime_iff_not_dvd.mpr
    intro W
    have A:=(formula_period _ hm).2 (period m) ⟨period_pos _,fun n hn=>periodic _ n hm hn⟩
    exact (by omega:m<p).not_ge (Nat.le_of_dvd (by omega) (prime_of_period P (W.trans A)))
  let s:=ordCompl[q] (exactFormula m)
  have J:s*q^(exactFormula m).factorization q=exactFormula m:=
    Nat.div_mul_cancel (Nat.ordProj_dvd _ _)
  have G:=projected_height P M L (Nat.ordCompl_pos q V.ne') (Nat.coprime_ordCompl Q V.ne')
    (B.of_dvd_right (Nat.ordCompl_dvd _ _))
    (b:=(exactFormula m).factorization q) (by rwa [J])
  have W:=transfer_log hm M
  have Z:ordCompl[q] m*q≤m:=by
    have C:q≤ordProj[q] m:=Nat.le_self_pow (Q.factorization_pos_of_dvd H D).ne' _
    exact (Nat.mul_le_mul_left _ C).trans_eq (Nat.div_mul_cancel (Nat.ordProj_dvd m q))
  have A:1<2*ordCompl[q] m:=by have :=Nat.ordCompl_pos q H;omega
  have :=clog_margin Q A (p:=p) (by rw [show q*(2*ordCompl[q] m)=2*(ordCompl[q] m*q) by ring];omega)
  have :=Nat.clog_pos Q.one_lt A
  unfold component at G
  omega

theorem peak_square (P:p.Prime) (hm:1<m) (large:2*m<p)
    (M:q∈m.primeFactors) (L:Linear.Range q p)
    (F:Period (m*p) (m*(p+1)) T):p^2∣T:=by
  have V:=(formula_period _ hm).1.1.1
  have K:tau m (exactFormula m)=2*m:=by
    have Z:=tau_full_period stabilize m (by omega)
    rw [(formula_period _ hm).1.1.reduce hm (period_pos _)] at Z
    exact le_antisymm (tau_bound _ _) (Z.ge.trans
      (mono_height hm (Nat.gcd_pos_of_pos_left _ (period_pos _)) (Nat.gcd_dvd_right _ _)))
  have S:m*(p+1)≤tau (m*p) (exactFormula m*p*p):=by
    rw [show exactFormula m*p*p=p^2*exactFormula m by ring,above_square hm P large V,K,
      show p*(2*m)=m*(2*p) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have H:=F.cross (hm.trans_le (Nat.le_mul_of_pos_right _ P.pos))
    (Nat.mul_pos V P.pos) P (height_below P hm large M L) S
  have :=P.factorization_pos_of_dvd (Nat.mul_pos V P.pos).ne' (dvd_mul_left ..)
  exact (P.pow_dvd_iff_le_factorization F.1.ne').mpr (by omega)

end Torus.Cutoff
