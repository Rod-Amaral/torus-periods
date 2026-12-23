import TorusFiveArborOrbitRayBandCross
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


def span (q a b:ℕ):=2^(a+1)*q^(b+2)
def upperLevel (q p b:ℕ):=2^(Nat.clog 2 (p+1))*q^(b+2)

theorem EdgeData.sample (E:EdgeData q p a b):
    IsLeast {r|Cutoff.Slice (2*q) p (2*q*q^b) r} (span q a b) ∧
    ∀r,Cutoff.Slice (2*q) p (2*q*q^b) r ↔ 0<r ∧ span q a b∣r:=by
  have P:=E.prime
  have Q:=E.qprime
  have :=E.big
  have :=E.large
  have V:Nat.Coprime p 2:=(Nat.coprime_primes P Nat.prime_two).mpr (by omega)
  have W:Nat.Coprime p q:=(Nat.coprime_primes P Q).mpr (by omega)
  have D:Nat.Coprime 2 q:=(Nat.coprime_primes Nat.prime_two Q).mpr (by omega)
  have H (r:ℕ) (Z:Cutoff.Slice (2*q) p (2*q*q^b) r):span q a b∣r:=by
    let n:=2^a*q^(b+1)
    have C:p.Coprime n:=(V.pow_right _).mul_right (W.pow_right _)
    have N:0<n:=by unfold n;positivity
    have B:tau (2*q*p) (n*p)<2*q*q^b:=E.below
    have X:2^(a+1)∣r:=by
      apply Z.divides (by omega) P (by omega) N Nat.prime_two (C.mul_right V) B _
        (dvd_mul_right ..)
      rw [mul_right_comm n,show n*p=saddle q p a b from rfl,E.left,mul_assoc]
      exact Nat.mul_le_mul_left 2 (minimum_paint P Q (by omega) (by omega) E.low E.hi.le)
    have Y:q^(b+1+1)∣r:=by
      apply Z.divides (by omega) P (by omega) N Q (C.mul_right W) B _ (dvd_mul_left ..)
      rw [mul_right_comm n,show n*p=saddle q p a b from rfl,E.right]
      exact Nat.mul_le_mul_left _ E.hi.le
    exact ((D.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd X Y
  have F (r:ℕ) (hr:0<r) (A:span q a b∣r):Cutoff.Slice (2*q) p (2*q*q^b) r:=by
    apply Cutoff.of_global P
    exact (E.level.2 _).mpr ⟨by have :=P.pos;positivity,Nat.mul_dvd_mul_left _ A⟩
  exact ⟨⟨F _ (by unfold span;positivity) dvd_rfl,fun _ R=>Nat.le_of_dvd R.1 (H _ R)⟩,
    fun r=>⟨fun R=>⟨R.1,H _ R⟩,fun R=>F _ R.1 R.2⟩⟩


end Torus.Duplex.Ridge.Palette
