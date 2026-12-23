import TorusFiveArborPlusEdge
namespace Torus.Duplex.Partial
open Digits Ovals Finset
variable {p a b k t n u v w : ℕ}

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem prime4782971 : Nat.Prime 4782971:=by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
  have H : ∀ i:Fin 2188, 2 ≤ i.val → ¬ i.val ∣ 4782971:=by decide
  intro m h l
  exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h

theorem peak28697826 :
    IsLeast {T:ℕ | 0<T ∧ PeakPeriod 4782971 T} 361102068154368 := by
  have R:=peak_at_base (b:=14) prime4782971 (by decide) (by decide)
  rwa [show baseHeight 4782971=361102068154368 by decide] at R

theorem width28697826 :
    IsLeast {L | SetPeriod 28697826 L} 16521727953572188676450942976 ∧
      ∀L,SetPeriod 28697826 L → 16521727953572188676450942976∣L:=by
  have R:=least (b:=14) prime4782971 (by decide) (by decide) (by decide) (by decide)
  rw [show baseHeight 4782971*2*4782971^2=16521727953572188676450942976 by decide] at R
  exact R
end Torus.Duplex.Partial
