import TorusFiveArborPlusForce
namespace Torus.Duplex.Partial
open Digits Ovals Finset
variable {p a b k t n u v w : ℕ}

open Extension

theorem extra (hp:p.Prime) (big:41≤p) (high:lo p<(exactFormula (6*p)).factorization 2) :
    baseHeight p*2*p^2∣exactFormula (6*p) := by
  let c:=3^(mid p+1)*p^2
  have E:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have D:Nat.Coprime 2 c:=((by decide:Nat.Coprime 2 3).pow_right _).mul_right (E.pow_right _)
  have U:=lower hp big
  have V:baseHeight p*p^2∣exactFormula (6*p):=by
    apply dvd_trans _ U
    apply Nat.mul_dvd_mul_right
    unfold peak
    split
    · exact dvd_refl _
    exact dvd_mul_right _ _
  have W:c∣exactFormula (6*p):=by
    rw [baseHeight,mul_assoc] at V
    exact (dvd_mul_left _ _).trans V
  have R:0<exactFormula (6*p):=by
    have H:=closed_all_widths (6*p) (by omega)
    rw [detFormula_eq] at H
    exact H.1.1.1
  have K:2^(lo p+1)∣exactFormula (6*p):=(Nat.prime_two.pow_dvd_iff_le_factorization R.ne').mpr high
  rw [show baseHeight p*2*p^2=2^(lo p+1)*c by unfold baseHeight c;ring]
  exact (D.pow_left _).mul_dvd_of_dvd_of_dvd K W

theorem ceiling (hp:p.Prime) (big:41≤p) (west:3*(p+1)≤2*2^lo p) (east:2*(p+1)≤3^mid p):
    exactFormula (6*p)∣baseHeight p*2*p^2 := by
  have Y := (sandwich (m:=6) (by decide) hp (by omega) (six_range big)).2
  have u : Nat.clog 2 (3*(p+1))≤lo p+1 :=
    (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (by rw [pow_succ'];exact west)
  have v : Nat.clog 3 (2*(p+1))≤mid p :=
    (Nat.clog_le_iff_le_pow (by decide:1<3)).mpr east
  rw [hi,six_factors,prod_pair (by decide),six_comp2,six_comp3,six_binary,six_ternary,
    show 6/2^1=3 by decide,show 6/3^1=2 by decide] at Y
  have T:0<mid p:=Nat.clog_pos (by decide:1<3) (by omega:1<p+1)
  apply Y.trans
  rw [baseHeight,show 2^lo p*3^(mid p+1)*2*p^2=p^2*(2^(lo p+1)*3^(mid p+1)) by ring]
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega)))

end Torus.Duplex.Partial
