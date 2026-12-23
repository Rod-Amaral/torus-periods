import TorusFiveArborLong
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem new6 : Tested (3559,3559,3562) 0 4 4:=by decide +kernel
theorem new14 : Tested (19,1953,1953) 1 5 1:=by decide +kernel
theorem new21 : Tested (21,353,1953) 1 6 2:=by decide +kernel
theorem new24 : Tested (18,1793,1953) 1 6 2:=by decide +kernel
theorem new26 : Tested (18,353,1953) 1 6 2:=by decide +kernel
theorem new28 : Tested (354,354,1797) 4 6 2:=by decide +kernel
theorem new4 : Tested (0,3557,3557) 4 6 5:=by decide +kernel
theorem new33 : Tested (357,357,357) 4 6 5:=by decide +kernel
theorem new35 : Tested (357,357,1797) 4 6 5:=by decide +kernel
theorem new40 : Tested (354,354,357) 4 6 5:=by decide +kernel
theorem new20 : Tested (354,357,1794) 2 7 2:=by decide +kernel

#print axioms new40

end Torus.Pencil.Fuse.Arbor
