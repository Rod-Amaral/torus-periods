import TorusFiveChainGridLabels
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

def rayOrder (a:ℕ) : List ℕ :=
  if a=128 then [1,5,2,6,3,4] else [4,2,7,5,3,6]

def fullRow (a:ℕ) := start false [(0,0),(65,0),(a,0)]
  (((rayOrder a).map fun t=>(slopeCode t,0))++List.replicate 4 (entire,0)) [] fullBits

set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
theorem first_row : fullRow 128=true:=by decide +kernel
theorem second_row : fullRow 258=true:=by decide +kernel

#print axioms first_row
#print axioms second_row

end Torus.Chain
