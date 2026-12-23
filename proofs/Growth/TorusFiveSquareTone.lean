import TorusFiveSquareWin
import TorusFiveBinary1728
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

set_option maxHeartbeats 32000000 in
theorem cap864 : HasCap 48 864 54 :=
  GridCert.cert (T:=#[(27,47),(9,540),(12,408),(18,697),(42,600),(9,623),
      (0,679),(18,168),(3,28),(15,713),(33,689),(33,108),
      (3,113),(36,823),(6,331),(27,460),(0,853),(36,840),
      (19,335),(1,540),(4,408),(10,121),(34,600),(1,623),
      (40,103),(10,744),(43,28),(7,713),(25,113),(25,684),
      (43,689),(28,823),(46,331),(19,172),(40,853),(28,552),
      (11,767),(41,108),(44,840),(2,553),(26,168),(41,767),
      (32,247),(2,312),(35,460),(47,569),(17,545),(17,252),
      (35,545),(20,679),(38,763),(11,604),(32,421),(20,120)]) (by decide +kernel)

theorem candidates : 54 ≤ tau 48 864 ∧ 60 ≤ tau 48 1728 :=
  ⟨le_tau (by decide) cap864,le_tau (by decide) BinaryLift.example1728⟩

theorem sufficient (a:tau 16 32≤18) (b:tau 16 64≤20) : exactFormula 48=6912:=by
  apply two_left.mpr
  have E:tau 48 864≤3*tau 16 32:=amplify_bound (p:=3) (by decide) (by decide : 0<16)
    (by decide : 0<2^5) (by decide) 1 3
  have G:tau 48 1728≤3*tau 16 64:=amplify_bound (p:=3) (by decide) (by decide : 0<16)
    (by decide : 0<2^6) (by decide) 1 3
  obtain ⟨l,m⟩:=candidates
  omega

#print axioms cap864
#print axioms sufficient

end Torus.Sixteen
