import TorusFiveArborOrbitRayOrbitPrime
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}

open Duplex


theorem three_root (P:p.Prime) (W:129*d+257≤p) (B:3^mid p≤2*(p+1)):
    Compels 3 p d (3^(mid p+1)):=by
  intro s N C T
  have J:=reduce Nat.prime_three P N (C.of_dvd_left (dvd_mul_left ..)) 1
  rw [pow_one] at J
  rw [J] at T
  have E:Nat.Coprime 3 p:=C.of_dvd_left (dvd_mul_right ..)
  have V:=E.mul_left (E.pow_left (s.factorization 3))
  have H:=primary_labels P (Nat.ordProj_pos s 3) (Trit.separated_three W) (V.mul_right V) T
  have G:=Tall.label_capacity Nat.prime_three Nat.one_pos (show 2≤p+1-d by omega)
    (k:=s.factorization 3)
  rw [pow_one,formula_odd_prime _ Nat.prime_three (by decide),Nat.factorization_pow_self Nat.prime_three] at G
  have Y:=G.mp H
  have J:mid p≤Nat.clog 3 (p+1-d):=by
    by_contra! L
    have X:=Nat.le_pow_clog Nat.prime_three.one_lt (p+1-d)
    have U:=Nat.pow_le_pow_right Nat.prime_three.pos (show Nat.clog 3 (p+1-d)+1≤mid p from L)
    rw [pow_succ'] at U
    omega
  exact (Nat.prime_three.pow_dvd_iff_le_factorization N.ne').mpr (by omega)

theorem double_stage (P:p.Prime) (W:129*d+257≤p) (B:3^mid p≤2*(p+1))
    (L:3*(p+1)≤2*2^Duplex.lo p+d+1):
    (exactFormula (6*p)).factorization 2≤Duplex.lo p+1:=by
  have V:Nat.Coprime p 2:=(Nat.coprime_primes P Nat.prime_two).mpr (by omega)
  have U:Nat.Coprime p 3:=(Nat.coprime_primes P Nat.prime_three).mpr (by omega)
  have C:Nat.Coprime (3*p) 2:=(by decide:Nat.Coprime 3 2).mul_left V
  have Y:target 2 1 (Duplex.lo p)=Duplex.lo p+1:=by
    rw [target,formula_binary _ Nat.one_pos,Nat.factorization_pow_self Nat.prime_two,add_comm]
  rw [show 6=3*2^1 by decide,←Y]
  apply reaches Nat.prime_two Nat.one_pos P (by decide:0<3) C U.symm
    (by rw [pow_one];omega) (by rw [pow_succ'];omega) (by rwa [pow_succ'])
    (by positivity) (three_root P W B)
  have K:0<baseHeight p*2:=by unfold baseHeight;positivity
  have J:p.Coprime (baseHeight p*2):=
    ((V.pow_right _).mul_right (U.pow_right _)).mul_right V
  have Z:=(heights P (by omega) K J).mpr ⟨dvd_mul_right ..,Or.inr (Or.inl (dvd_refl _))⟩
  rw [Y,show 3*2^1=6 by decide,show 3^(mid p+1)*p*2^(Duplex.lo p+1)=baseHeight p*2*p by
    unfold baseHeight;ring,Z]
  ring_nf
  exact le_rfl
end Torus.High
