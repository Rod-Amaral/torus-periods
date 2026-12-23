import TorusFiveGridCert
namespace Torus.TwentyFour
set_option maxHeartbeats 15000000 in
theorem cap432 : HasCap 24 432 33 :=
  GridCert.cert (T:=#[(12,426),(3,177),(6,227),(21,321),(6,314),(12,293),
      (18,371),(3,357),(0,221),(0,162),(18,98),(4,210),
      (19,249),(22,155),(13,249),(22,386),(4,365),(10,11),
      (19,429),(16,5),(16,234),(10,26),(8,234),(23,33),
      (2,227),(17,321),(2,26),(8,293),(14,371),(23,69),
      (20,365),(20,354),(14,386)]) (by decide +kernel)

#print axioms cap432
end Torus.TwentyFour
