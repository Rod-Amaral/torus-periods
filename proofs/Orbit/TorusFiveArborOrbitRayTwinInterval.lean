import TorusFiveArborOrbitRayTwinStable
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}

open Duplex


theorem twin_interval (P:p.Prime) (M:8192≤3^b)
    (J:close 8192 (3*3^b) (2*2^a)) (U:close 2048 p (3^b)):
    Stable p a b:=by
  unfold close at J U
  have K:Duplex.lo p=a:=power_level Nat.prime_two (by omega) (by omega)
  apply twin_stable P K (by omega)
  · unfold Partial.shortage Trit.limit
    omega
  unfold Partial.shortage Trit.limit
  omega

theorem twin_match (N:ℕ):
    ∃a b:ℕ,N<3^b ∧ close 8192 (3*3^b) (2*2^a):=by
  obtain ⟨k,M,B⟩:=matching (by decide:0<2) (by decide:0<8192) Nat.prime_three.pos (N+1)
  obtain ⟨j,J⟩:=B 2 (Nat.prime_two.mem_primeFactors_self)
  have D:0<k:=by omega
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le D
  rw [add_comm 1,pow_succ'] at J
  have L:N<3^b:=lt_of_le_of_lt (by omega:N≤b) (Nat.lt_pow_self Nat.prime_three.one_lt)
  have G:0<j:=by
    by_contra! h
    rw [show j=0 by omega,pow_zero] at J
    unfold close at J
    omega
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le G
  rw [add_comm 1,pow_succ'] at J
  exact ⟨a,b,L,J⟩

end Torus.High
