import TorusFiveGridCert
import TorusFiveSixFinal

namespace Torus.BinaryLift

set_option maxHeartbeats 15000000 in
theorem example432 : HasCap 48 432 42 :=
  GridCert.cert (T:=#[(42,424),(21,78),(27,252),(3,288),(18,197),(6,230),
      (3,150),(6,151),(30,7),(30,158),(42,245),(27,114),
      (33,216),(18,208),(10,208),(37,150),(43,324),(19,72),
      (34,125),(22,158),(19,222),(22,79),(46,223),(46,230),
      (10,317),(43,42),(1,144),(34,280),(2,424),(29,78),
      (35,108),(11,144),(26,101),(14,374),(11,6),(14,295),
      (38,151),(38,14),(2,341),(35,258),(41,72),(26,352)]) (by decide +kernel)

set_option maxHeartbeats 15000000 in
theorem example32 : HasCap 16 32 18 :=
  GridCert.cert (T:=#[(6,5),(9,15),(8,21),(14,11),(11,27),(7,16),
      (15,0),(4,20),(1,5),(14,4),(10,3),(6,20),
      (11,25),(12,3),(7,11),(1,16),(12,4),(9,0)]) (by decide +kernel)

set_option maxHeartbeats 15000000 in
theorem example64 : HasCap 16 64 20 :=
  GridCert.cert (T:=#[(1,20),(15,50),(15,57),(13,45),(2,17),(13,42),
      (10,1),(8,49),(7,16),(1,50),(8,52),(7,25),
      (0,6),(2,24),(14,62),(5,45),(10,6),(0,33),
      (4,46),(11,26)]) (by decide +kernel)

theorem square_lower : 14 ≤ tau 16 16 := by
  have large := le_tau (by decide) example432
  have small : tau 48 432 ≤ 3*tau 16 16 :=
    amplify_bound (p:=3) (by decide) (by decide : 0<16)
      (by decide : 0<16) (by decide) 1 3
  omega

theorem square_if (h : tau 16 16 ≤ 14) : tau 48 432=3*tau 16 16 := by
  refine le_antisymm (amplify_bound (p:=3) (by decide) (by decide : 0<16)
    (by decide : 0<16) (by decide) 1 3) ?_
  exact (Nat.mul_le_mul_left 3 h).trans (le_tau (by decide) example432)

#print axioms square_if
#print axioms example32
#print axioms example64
end Torus.BinaryLift
