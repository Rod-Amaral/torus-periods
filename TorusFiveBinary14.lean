import TorusFiveBinaryCert

/-! A configuration at width 14 and height 28. -/
namespace Torus.BinaryCases

def points14 : Array Point := #[
  (10,24), (2,4), (8,10), (8,4), (10,22), (2,26),
  (13,8), (13,16), (9,22), (3,16), (5,10), (5,26),
  (0,5), (7,5), (0,7), (7,7)]

set_option maxHeartbeats 3200000 in
theorem cap14 : HasCap 14 28 16 :=
  cert (T:=points14) (b:=2) (by decide +kernel)

#print axioms cap14
end Torus.BinaryCases
