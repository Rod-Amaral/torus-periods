import TorusFiveArborDoubleScan
namespace Torus.Projection.Box.Cycle
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

def point (i:ℕ):Point:=
  ([(0,49530),(0,90756),(10,170130),(20,8130),(16,135630),
    (22,192630),(28,135030),(4,161280),(26,161280),(2,90030),
    (8,170130),(14,68130),(15,55656),(1,19530),(7,49530),
    (13,8130),(19,26280),(11,26280),(17,192630),(23,94530),
    (29,87030),(15,145030),(25,55030),(5,55030),(6,107001),
    (12,98901),(18,139401),(24,98901),(10,178875),(20,77625),
    (6,161275),(12,113275),(18,120775),(24,86275),(16,75775),
    (22,45775),(28,48775),(4,153775),(26,8275),(2,86275),
    (8,116275),(14,45775),(21,151875),(27,114375),(3,73875),
    (9,111375),(25,43281),(5,144531),(21,59401),(27,162001),
    (3,1),(9,67501),(1,138781),(7,98281),(13,79381),
    (19,146881),(11,38881),(17,79381),(23,146881),(29,30781)]:List Point)[i]?.getD (0,0)

def cap30 (i:Fin 60):Point:=point i.val

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem cap:Cap 30 202500 cap30:=by
  apply certify (g:=point)
  decide +kernel

#print axioms cap

end Torus.Projection.Box.Cycle
