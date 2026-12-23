import TorusFiveChainGridLabels
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

def shortRow (a k:ℕ) := start false [(0,0),(65,0),(a,0)]
  ((((rayList a).erase k).map fun t=>(slopeCode t,0))++[(act2,0)]) [] fullBits

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
theorem omit128_0 : shortRow 128 1=true:=by decide +kernel
theorem omit128_1 : shortRow 128 2=true:=by decide +kernel
theorem omit128_2 : shortRow 128 3=true:=by decide +kernel
theorem omit128_3 : shortRow 128 4=true:=by decide +kernel
theorem omit128_4 : shortRow 128 5=true:=by decide +kernel
theorem omit128_5 : shortRow 128 6=true:=by decide +kernel
theorem omit258_0 : shortRow 258 2=true:=by decide +kernel
theorem omit258_1 : shortRow 258 3=true:=by decide +kernel
theorem omit258_2 : shortRow 258 4=true:=by decide +kernel
theorem omit258_3 : shortRow 258 5=true:=by decide +kernel
theorem omit258_4 : shortRow 258 6=true:=by decide +kernel
theorem omit258_5 : shortRow 258 7=true:=by decide +kernel

theorem all_short (a k:ℕ) (h:a=128 ∨ a=258) (hk:k∈rayList a) :
    shortRow a k=true:=by
  rcases h with rfl|rfl <;> simp [rayList] at hk
  · rcases hk with rfl|rfl|rfl|rfl|rfl|rfl
    · exact omit128_0
    · exact omit128_1
    · exact omit128_2
    · exact omit128_3
    · exact omit128_4
    · exact omit128_5
  · rcases hk with rfl|rfl|rfl|rfl|rfl|rfl
    · exact omit258_0
    · exact omit258_1
    · exact omit258_2
    · exact omit258_3
    · exact omit258_4
    · exact omit258_5

#print axioms all_short

end Torus.Chain
