import TorusFiveBinaryCert

/-! A configuration at width 22 and height 88. -/
namespace Torus.BinaryCases

def points22 : Array Point := #[
  (8,24), (8,32), (4,20), (18,42), (14,32), (14,2),
  (4,14), (16,50), (3,34), (1,30), (7,24), (1,58),
  (17,0), (15,2), (15,72), (3,52), (0,1), (11,1),
  (0,11), (11,11), (6,61), (17,61), (18,47), (7,47)]

set_option maxHeartbeats 3200000 in
theorem cap22 : HasCap 22 88 24 :=
  cert (T:=points22) (b:=4) (by decide +kernel)

#print axioms cap22
end Torus.BinaryCases
