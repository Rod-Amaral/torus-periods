import TorusFiveArborOrbitRayTwinShort
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}

open Duplex


set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem twin_blocks (N:ℕ):
    ∃a b:ℕ,∃I J:Finset ℕ,I.card=N ∧ J.card=N ∧
      (∀p∈I,N<p ∧ p.Prime ∧ p+1≤3^b ∧ close 2048 p (3^b) ∧ 3*(p+1)≤2*2^a) ∧
      (∀p∈J,N<p ∧ p.Prime ∧ 3^b<p+1 ∧ close 2048 p (3^b) ∧ 2*2^a<3*(p+1)) ∧
      ∀p:ℕ,p.Prime→close 2048 p (3^b)→Stable p a b:=by
  obtain ⟨L,F⟩:=many_short_primes N 32768 (by decide)
  obtain ⟨a,b,G,H⟩:=twin_match (2*(N+L)+65536)
  obtain ⟨I,X,V⟩:=F (3^b-3^b/4096) (by omega)
  obtain ⟨J,Y,U⟩:=F (3^b+3^b/4096) (by omega)
  refine ⟨a,b,I,J,X,Y,?_,?_,fun _ P=>twin_interval P (by omega) H⟩
  · intro p B
    obtain ⟨P,C,D⟩:=V p B
    unfold close at H
    exact ⟨by omega,P,by omega,⟨by omega,by omega⟩,by omega⟩
  intro p B
  obtain ⟨P,C,D⟩:=U p B
  unfold close at H
  exact ⟨by omega,P,by omega,⟨by omega,by omega⟩,by omega⟩

end Torus.High
