import TorusFiveArborOrbitRayTwinBlocks
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}

open Duplex


theorem twin_bands (N:ℕ):
    ∃C:ℕ,∃I J:Finset ℕ,I.card=N ∧ J.card=N ∧
      (∀p∈I,N<p ∧ p.Prime ∧ IsLeast {r:ℕ|0<r∧PeakPeriod p r} (2*C)) ∧
      (∀q∈J,N<q ∧ q.Prime ∧ IsLeast {r:ℕ|0<r∧PeakPeriod q r} C) ∧
      (∀p∈I,∀q∈J,p<q) ∧
      (∀p∈I∪J,IsLeast {r|SetPeriod (6*p) r} (2*C*p^2)) ∧
      (∀p∈I,∀q∈J,∀x:ℕ,p≤x→x≤q→x.Prime→IsLeast {r|SetPeriod (6*x) r} (2*C*x^2)):=by
  obtain ⟨a,b,I,J,U,V,W,Y,H⟩:=twin_blocks (N+41)
  obtain ⟨I',G,D⟩:=exists_subset_card_eq (by omega:N≤I.card)
  obtain ⟨J',K,T⟩:=exists_subset_card_eq (by omega:N≤J.card)
  let C:=9*2^a*3^b
  have E:2*C=18*2^a*3^b:=by unfold C;ring
  refine ⟨C,I',J',D,T,?_,?_,?_,?_,?_⟩
  · intro p L
    obtain ⟨F,P,B,A,_⟩:=W p (G L)
    have R:=(H p P A).peak_period P (by omega)
    rw [ite_eq_left B] at R
    exact ⟨by omega,P,by rw [E];exact R⟩
  · intro q L
    obtain ⟨F,Q,B,A,_⟩:=Y q (K L)
    have R:=(H q Q A).peak_period Q (by omega)
    rw [ite_eq_right B.not_ge] at R
    exact ⟨by omega,Q,R⟩
  · intro p L q M
    have :=(W p (G L)).2.2.1
    have :=(Y q (K M)).2.2.1
    omega
  · intro p L
    rw [E]
    rcases mem_union.mp L with B|B
    · obtain ⟨_,P,_,A,_⟩:=W p (G B)
      exact (H p P A).true_period P
    obtain ⟨_,P,_,A,_⟩:=Y p (K B)
    exact (H p P A).true_period P
  intro p L q M x X Z P
  rw [E]
  have A:=(W p (G L)).2.2.2.1.2
  have B:=(Y q (K M)).2.2.2.1.1
  exact (H x P ⟨by omega,by omega⟩).true_period P

end Torus.High
