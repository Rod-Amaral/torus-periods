import TorusFiveTwinGridTable
namespace Torus.Weave
open Torus.Sixteen Finset

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
theorem test10 : exclude 10=true:=by decide +kernel
theorem test11 : exclude 11=true:=by decide +kernel
theorem test12 : exclude 12=true:=by decide +kernel
theorem test13 : exclude 13=true:=by decide +kernel
theorem test14 : exclude 14=true:=by decide +kernel
#print axioms test10
#print axioms test11
#print axioms test12
#print axioms test13
#print axioms test14

end Torus.Weave
