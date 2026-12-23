import TorusFiveArborOrbitRayPowerStrip
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

def CrestPeriod (q p T:ℕ):Prop:=∀k:ℕ,
  tau (2*q*p) (p+p^2*(k+T))=2*q*(p+1) ↔ tau (2*q*p) (p+p^2*k)=2*q*(p+1)

theorem power_peak (P:p.Prime) (Q:q.Prime) (odd:2<q) (large:12*q+4≤p)
    (hi:q^b<p+1) (high:2*(p+1)≤q^(b+1)):
    CrestPeriod q p l ↔ 2^(Nat.clog 2 (p+1))*q^(b+2)∣l:=by
  let R:=2^(Nat.clog 2 (p+1))*q^(b+2)
  have V:Nat.Coprime p R:=by
    have X:Nat.Coprime p 2:=(Nat.coprime_primes P Nat.prime_two).mpr (by omega)
    have Y:Nat.Coprime p q:=(Nat.coprime_primes P Q).mpr (by omega)
    exact (X.pow_right _).mul_right (Y.pow_right _)
  have F (k:ℕ):tau (2*q*p) (p+p^2*k)=2*q*(p+1) ↔ R∣1+p*k:=by
    have c:p.Coprime (1+p*k):=by
      have e:1 ≡ 1+p*k [MOD p]:=(Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simp)
      rw [Nat.Coprime,Nat.gcd_comm,←e.gcd_eq,Nat.gcd_one_left]
    rw [show p+p^2*k=(1+p*k)*p by ring]
    exact power_hit P Q odd large hi high (by omega) c
  unfold CrestPeriod
  simp only [F]
  simp only [Nat.mul_add,←Nat.add_assoc]
  constructor
  · intro H
    obtain ⟨x,hx,he⟩:=Nat.chineseRemainder V 1 0
    have pos:0<x:=by
      by_contra! no
      rw [show x=0 by omega] at hx
      have :=hx.gcd_eq
      rw [Nat.gcd_zero_left,Nat.gcd_one_left] at this
      exact P.ne_one this
    obtain ⟨k,hk⟩:=(Nat.modEq_iff_dvd' (show 1≤x by omega)).mp hx.symm
    rw [show x=1+p*k by omega] at he
    have E:R∣1+p*k:=(he.dvd_iff dvd_rfl).mpr (dvd_zero _)
    exact V.symm.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right E).mpr ((H k).mpr E))
  intro B k
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right B p)).symm

theorem power_peak_least (P:p.Prime) (Q:q.Prime) (odd:2<q) (large:12*q+4≤p)
    (hi:q^b<p+1) (high:2*(p+1)≤q^(b+1)):
    IsLeast {T:ℕ|0<T ∧ CrestPeriod q p T} (2^(Nat.clog 2 (p+1))*q^(b+2)):=
  ⟨⟨by have :=Q.pos;positivity,(power_peak P Q odd large hi high).mpr dvd_rfl⟩,
    fun _ h=>Nat.le_of_dvd h.1 ((power_peak P Q odd large hi high).mp h.2)⟩

end Torus.Duplex.Ridge.Palette
