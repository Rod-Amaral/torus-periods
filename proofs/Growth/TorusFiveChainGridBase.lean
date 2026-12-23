import TorusFiveTwinGridWin
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

set_option maxHeartbeats 15000000 in
theorem twentyTwo : HasCap 16 64 22 :=
  GridCert.cert (T:=#[(0,0),(4,8),(8,32),(12,40),(0,2),(4,2),(8,34),(12,34),(1,0),(3,8),(11,16),(13,16),(9,40),(7,56),(1,1),(3,5),(5,17),(7,37),(9,1),(11,37),(13,17),(15,5)]) (by decide +kernel)

theorem lower64 : 22 ≤ tau 16 64 := le_tau (by decide) twentyTwo

theorem need66 (h:exactFormula 48=6912) : 66 ≤ tau 48 1728 := by
  rw [Weave.one_left.mp h]
  have g:=lower64
  omega

#print axioms twentyTwo
#print axioms need66

end Torus.Chain
