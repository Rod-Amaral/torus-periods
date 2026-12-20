import TorusFiveBinaryCert

/-! A configuration at width 10 and height 10. -/
namespace Torus.BinaryCases

def points10 : Array Point := #[
  (0,1), (0,0), (2,7), (6,7), (6,8), (4,6),
  (1,5), (5,8), (5,9), (7,0), (9,9), (1,6)]

set_option maxHeartbeats 3200000 in
theorem cap10 : HasCap 10 10 12 :=
  cert (T:=points10) (b:=1) (by decide +kernel)

#print axioms cap10
end Torus.BinaryCases
