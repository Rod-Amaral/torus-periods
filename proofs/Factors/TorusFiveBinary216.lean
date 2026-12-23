import TorusFiveGridCert

namespace Torus.BinaryLift
/-! Transpose just the binary component of the width-24, height-432 witness. -/
set_option maxHeartbeats 15000000 in
theorem cap216 : HasCap 48 216 33 :=
  GridCert.cert (T:=#[(42,156),(33,123),(3,38),(33,213),(42,206),(21,212),
      (3,74),(21,195),(45,32),(18,0),(18,98),(34,156),
      (25,195),(43,182),(25,141),(34,62),(13,68),(43,146),
      (13,51),(37,32),(10,72),(10,26),(26,72),(17,87),
      (35,146),(17,105),(26,26),(5,104),(35,182),(5,15),
      (29,68),(2,84),(2,62)]) (by decide +kernel)

#print axioms cap216
end Torus.BinaryLift
