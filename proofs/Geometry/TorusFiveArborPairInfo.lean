import TorusFiveArborTravel
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem pairInfo : ∀n∈[913,914],∀s∈collection n,∀x y:Fin 4,x.val+y.val≤3 →
    verifiedAt s x y 23 4:=by decide +kernel
theorem looseInfo : ∀s∈collection 900,∀x y:Fin 4,x.val+y.val≤3 →
    verifiedAt s x y 23 5:=by decide +kernel
#print axioms pairInfo

end Torus.Pencil.Fuse.Arbor
