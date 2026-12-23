import TorusFiveArborOrbitRayTwinInterval
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}

open Duplex


theorem many_short_primes (N:ℕ) :
    ∀d:ℕ,0<d→∃L:ℕ,∀x:ℕ,L≤x→∃S:Finset ℕ,S.card=N ∧
      ∀p∈S,p.Prime ∧ x<p ∧ d*(p-x)≤x:=by
  induction N with
  | zero=>exact fun _ _=>⟨0,fun _ _=>⟨∅,by simp⟩⟩
  | succ N ih=>
    intro d D
    obtain ⟨L,F⟩:=short_prime (4*d) (by omega)
    obtain ⟨K,G⟩:=ih (4*d) (by omega)
    refine ⟨L+K,fun x H=>?_⟩
    obtain ⟨q,Q,Y,U⟩:=F x (by omega)
    obtain ⟨S,C,V⟩:=G q (by omega)
    have O:q∉S:=fun h=>(V q h).2.1.false
    rw [mul_assoc] at U
    refine ⟨insert q S,by rw [card_insert_of_notMem O,C],?_⟩
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨Q,Y,by omega⟩
    obtain ⟨P,I,W⟩:=V p hp
    rw [mul_assoc] at W
    have :=Nat.le_mul_of_pos_left (q-x) D
    refine ⟨P,by omega,?_⟩
    rw [show p-x=p-q+(q-x) by omega,Nat.mul_add]
    omega

end Torus.High
