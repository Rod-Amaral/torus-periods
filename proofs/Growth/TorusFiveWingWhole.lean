import TorusFiveWingForms
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem form10 : records 7 7 0 0 1:=by decide +kernel
theorem form20 : records 7 7 0 1 2:=by decide +kernel
theorem form21 : records 7 7 1 0 2:=by decide +kernel
theorem form30 : records 7 7 1 1 3:=by decide +kernel
theorem form40 : records 7 7 1 4 4:=by decide +kernel
theorem form41 : records 7 7 4 1 4:=by decide +kernel
theorem form50 : records 7 7 4 4 5:=by decide +kernel

#print axioms form10
#print axioms form50

end Torus.Pencil.Fuse.Wing
