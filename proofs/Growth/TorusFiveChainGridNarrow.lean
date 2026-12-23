import TorusFiveChainGridSearch
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

def narrowTest (d a:ℕ) := start true [(0,harsh),(d,0),(a,harsh)] (List.replicate 4 (act0,harsh)) [] fullBits

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
theorem small_1_128 : narrowTest 1 128=true:=by decide +kernel
theorem small_1_130 : narrowTest 1 130=true:=by decide +kernel
theorem small_1_256 : narrowTest 1 256=true:=by decide +kernel
theorem small_1_258 : narrowTest 1 258=true:=by decide +kernel
theorem small_1_260 : narrowTest 1 260=true:=by decide +kernel
theorem small_1_262 : narrowTest 1 262=true:=by decide +kernel
theorem small_65_128 : narrowTest 65 128=true:=by decide +kernel
theorem small_65_258 : narrowTest 65 258=true:=by decide +kernel

#print axioms small_1_128
#print axioms small_65_258

end Torus.Chain
