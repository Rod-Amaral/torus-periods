import TorusFiveChainGridBase
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

set_option maxHeartbeats 55000000 in
theorem sixtySix : HasCap 48 1728 66 :=
  GridCert.cert (T:=#[(0,1344),(36,840),(24,1248),(12,552),(0,1666),(36,1666),
      (24,802),(12,802),(33,1408),(3,328),(27,1168),(45,1296),
      (9,424),(39,760),(33,641),(3,389),(21,1361),(39,677),
      (9,641),(27,1253),(45,1361),(15,1541),(40,552),(4,96),
      (16,1416),(28,768),(4,1438),(16,574),(28,1150),(40,286),
      (7,784),(37,1336),(13,1296),(43,928),(31,904),(1,424),
      (37,1163),(43,839),(1,731),(7,839),(13,11),(19,1127),
      (25,155),(31,551),(20,840),(8,1248),(44,1128),(32,768),
      (32,1006),(20,1006),(8,718),(44,718),(5,856),(23,784),
      (47,1192),(17,328),(29,144),(11,928),(11,1163),(5,119),
      (47,1595),(41,407),(35,11),(29,407),(23,1019),(17,695)]) (by decide +kernel)

theorem lower1728 : 66 ≤ tau 48 1728 := le_tau (by decide) sixtySix

theorem sufficient (h:tau 16 64 ≤ 22) : exactFormula 48=6912 :=
  Weave.one_left.mpr (le_antisymm (amplify_bound (p:=3) (by decide) (by decide : 0<16)
    (by decide : 0<2^6) (by decide) 1 3) ((Nat.mul_le_mul_left 3 h).trans lower1728))

#print axioms sixtySix
#print axioms sufficient

end Torus.Chain
