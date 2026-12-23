import TorusFiveArborPlateSection
import TorusFiveArborDoubleScan
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}

namespace Plate
open Torus.Tree
variable {i j l x y:ι} {S T U V:Finset ι} {α β γ μ ν ξ:ZMod 3} {f:ι→Point}

open Torus.Compression.SectionLine
variable {d:Option (ZMod 3)} {r:ZMod 3} {L:ℕ}

def witness (i:ℕ):Point:=
  ([(9,3),(6,1),(26,18),(26,21),(4,25),
    (22,22),(1,26),(4,3),(2,12),(21,26),
    (24,2),(24,6),(5,16),(11,19),(2,11),
    (5,8),(22,5),(7,9),(12,4),(6,8)]:List Point)[i]?.getD (0,0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem twenty:Cap 27 27 (fun i:Fin 20=>witness i.val):=by
  apply Torus.Projection.Box.Cycle.certify (g:=witness)
  decide +kernel

theorem interval_square:tau 27 27=20 ∨ tau 27 27=21:=by
  have B:=Torus.le_tau (k:=20) (by decide:0<27) (n:=27) ⟨_,twenty⟩
  have:=square_bound
  omega

#print axioms twenty
#print axioms interval_square

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan
