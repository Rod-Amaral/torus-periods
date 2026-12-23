import TorusFiveArborTravel
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem nineInfo : ∀s∈collection 914,∀x y:Fin 8,x.val+y.val≤9 → verifiedAt s x y 18 2:=by decide +kernel
#print axioms nineInfo

end Torus.Pencil.Fuse.Arbor
