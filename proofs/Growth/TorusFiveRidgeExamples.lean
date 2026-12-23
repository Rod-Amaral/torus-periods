import TorusFiveRidgeFormula
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

theorem width989146 : IsLeast {M | SetPeriod 989146 M} 1015805915901727342592 :=
  band89a (p:=5557) (by
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
    have H : ∀ i:Fin 75, 2 ≤ i.val → ¬ i.val ∣ 5557 := by decide
    intro m h l
    exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h) (by decide) (by decide)

theorem width1236922 : IsLeast {M | SetPeriod 1236922 M} 3176907450870494396416 :=
  band89b (p:=6949) (by
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
    have H : ∀ i:Fin 84, 2 ≤ i.val → ¬ i.val ∣ 6949 := by decide
    intro m h l
    exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h) (by decide) (by decide)

theorem width97554502 : IsLeast {M | SetPeriod 97554502 M} 112560120249106870294299017216 :=
  band89c (p:=548059) (by
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
    have H : ∀ i:Fin 741, 2 ≤ i.val → ¬ i.val ∣ 548059 := by decide
    intro m h l
    exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h) (by decide) (by decide)

#print axioms width989146
#print axioms width1236922
#print axioms width97554502
end Torus.Duplex.Ridge
