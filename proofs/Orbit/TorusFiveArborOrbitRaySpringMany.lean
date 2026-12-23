import TorusFiveArborOrbitRaySpringInterval
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}

open Duplex


set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem spring_many (N:ℕ):
    ∃p:ℕ,N<p ∧ p.Prime ∧ 2*2^Duplex.lo p<3*(p+1) ∧
    2^Duplex.lo p+2*3^mid p<4*(p+1) ∧
    IsLeast {r|SetPeriod (6*p) r} (baseHeight p*6*p^2):=by
  obtain ⟨L,F⟩:=short_prime 3072 (by decide)
  obtain ⟨a,b,G,J⟩:=match_power Nat.prime_three (by decide) (2*((N+L+16384)+1))
  have U:=match_bound Nat.prime_three.pos G J
  obtain ⟨p,P,I,H⟩:=F (2^(a+1)/3) (by omega)
  exact ⟨p,by omega,P,spring_interval (a:=a) (b:=b) P J ((Nat.le_add_left _ _).trans U) I H⟩

end Torus.High
