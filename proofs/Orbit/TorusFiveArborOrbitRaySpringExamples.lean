import TorusFiveArborOrbitRaySpringExact
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}

open Duplex


set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem prime683 : Nat.Prime 683:=by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
  have H : ∀ i:Fin 27, 2 ≤ i.val → ¬ i.val ∣ 683:=by decide
  intro m h l
  exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h

theorem width4098 : IsLeast {r|SetPeriod 4098 r} 6268179105792:=by
  have H:=spring_set (d:=3) prime683 (by decide) (by decide) (Or.inl (by decide))
  rw [show baseHeight 683*6*683^2=6268179105792 by decide] at H
  exact H

theorem prime5471 : Nat.Prime 5471:=by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
  have H : ∀ i:Fin 74, 2 ≤ i.val → ¬ i.val ∣ 5471:=by decide
  intro m h l
  exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h

theorem width32826 : IsLeast {r|SetPeriod 32826 r} 28957823454560256:=by
  have H:=spring_set (d:=31) prime5471 (by decide) (by decide) (Or.inl (by decide))
  rw [show baseHeight 5471*6*5471^2=28957823454560256 by decide] at H
  exact H

end Torus.High
