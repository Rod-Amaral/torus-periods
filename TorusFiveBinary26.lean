import TorusFiveBinaryCert

/-! A configuration at width 26 and height 104. -/
namespace Torus.BinaryCases

def points26 : Array Point := #[
  (20,8), (8,32), (8,92), (4,50), (22,76), (18,66),
  (18,58), (6,34), (20,38), (4,22), (3,72), (23,66),
  (23,74), (3,88), (25,34), (11,90), (11,62), (9,54),
  (19,28), (25,52), (0,33), (13,33), (0,91), (13,91),
  (22,61), (9,61), (6,103), (19,103)]

set_option maxHeartbeats 3200000 in
theorem cap26 : HasCap 26 104 28 :=
  cert (T:=points26) (b:=4) (by decide +kernel)

#print axioms cap26
end Torus.BinaryCases
