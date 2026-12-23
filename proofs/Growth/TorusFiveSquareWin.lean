import TorusFiveSquareUpper
import TorusFiveBinaryThreeCases
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

theorem cap432 : HasCap 48 432 42 := BinaryLift.example432

theorem sizes : tau 16 16=14 ∧ tau 48 432=42:=by
  have sm := le_antisymm upper16 BinaryLift.square_lower
  exact ⟨sm,by rw [BinaryLift.square_if upper16,sm]⟩

theorem two_left : exactFormula 48 = 6912 ↔
    tau 48 864=3*tau 16 32 ∧ tau 48 1728=3*tau 16 64:=by
  rw [BinaryLift.restricted48,sizes.1,sizes.2,and_iff_right (by decide)]

#print axioms cap432
#print axioms sizes
#print axioms two_left

end Torus.Sixteen
