import TorusFiveArborScreen
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def once (x y:ℕ):Prop :=
  x+y≤2 ∨ x=4 ∧ y=4 ∨ x=4 ∧ y=5 ∨ x=5 ∧ y=4 ∨ x=8 ∧ y=8
instance (x y:ℕ):Decidable (once x y):=by unfold once;infer_instance
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem testII : ∀x y:Fin 9,once x y → reject 6 2 x y:=by decide +kernel
#print axioms testII

end Torus.Pencil.Fuse.Arbor
