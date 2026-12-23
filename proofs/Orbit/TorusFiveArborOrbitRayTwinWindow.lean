import TorusFiveArborOrbitRayTwinGain
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}

open Duplex


theorem twin_stage (P:p.Prime) (W:129*d+257≤p)
    (L:3*(p+1)≤2*2^Duplex.lo p+d+1):
    (exactFormula (6*p)).factorization 2≤Duplex.lo p+1:=by
  have V:Nat.Coprime p 2:=(Nat.coprime_primes P Nat.prime_two).mpr (by omega)
  have U:Nat.Coprime p 3:=(Nat.coprime_primes P Nat.prime_three).mpr (by omega)
  have C:Nat.Coprime (3*p) 2:=(by decide:Nat.Coprime 3 2).mul_left V
  have Y:target 2 1 (Duplex.lo p)=Duplex.lo p+1:=by
    rw [target,formula_binary _ Nat.one_pos,Nat.factorization_pow_self Nat.prime_two,add_comm]
  rw [show 6=3*2^1 by decide,←Y]
  apply (stage Nat.prime_two Nat.one_pos P (by decide:0<3) C U.symm
    (by rw [pow_one];omega) (by rw [pow_succ'];omega)).mpr
  intro s N D _ T
  have M:p+1≤2^Duplex.lo p:=Nat.le_pow_clog Nat.prime_two.one_lt _
  rw [pow_succ'] at T
  rw [Y,show 3*2^1=6 by decide,pow_one]
  exact Trit.Twin.gain P W (by rw [pow_succ'];omega) N D (by omega)

theorem twin_upper (P:p.Prime) (W:129*d+257≤p)
    (L:3*(p+1)≤2*2^Duplex.lo p+d+1)
    (B:2*(p+1)≤3^mid p):
    exactFormula (6*p)∣baseHeight p*2*p^2:=by
  have V:=twin_stage P W L
  have Y:0<mid p:=Nat.clog_pos Nat.prime_three.one_lt (by omega:1<p+1)
  have H:3^(mid p-1)<p+1:=by
    by_contra! h
    have X:mid p≤mid p-1:=(Nat.clog_le_iff_le_pow Nat.prime_three.one_lt).mpr h
    omega
  have M:p+1≤2^Duplex.lo p:=Nat.le_pow_clog Nat.prime_two.one_lt _
  have K:3*(p+1)≤2^(Duplex.lo p+1+1):=by rw [pow_succ',pow_succ'];omega
  have J:= (power_bracket P Nat.prime_three (by decide) (by omega) H
    (by rw [Nat.sub_add_cancel Y];exact B) K).2
  rw [show mid p-1+2=mid p+1 by omega,show 2*3=6 by decide] at J
  obtain ⟨r,G⟩:=J
  have U:2∣r:=by
    have X:2^(Duplex.lo p+2)∣exactFormula (6*p)*r:=by rw [←G];exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    by_contra E
    have Z:=Nat.prime_two.coprime_iff_not_dvd.mpr E
    have F:=(Z.pow_left (Duplex.lo p+2)).dvd_of_dvd_mul_right X
    have :=(Nat.prime_two.pow_dvd_iff_le_factorization (formula_period _ (by omega:1<6*p)).1.1.1.ne').mp F
    omega
  obtain ⟨s,rfl⟩:=U
  refine ⟨s,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide:0<2)
  rw [baseHeight,show 2*(2^Duplex.lo p*3^(mid p+1)*2*p^2)=p^2*(2^(Duplex.lo p+1+1)*3^(mid p+1)) by ring,G]
  ring

end Torus.High
