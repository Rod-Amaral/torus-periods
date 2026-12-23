import TorusFiveArborHeavyTest
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def pairedCheck (a b c:Vec):Prop :=
  ∀x y:Fin 27,3≤x.val → 3≤y.val →
   pays (row b) (row c) (row a) x y 89 (fun _=>4) →
   pays (row c) (row a) (row b) x y 89 (fun _=>4) → False
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192

instance (a b c:Vec):Decidable (pairedCheck a b c):=by unfold pairedCheck;infer_instance

theorem pairedTest : ∀a∈threeOrders 0 9,∀b∈threeOrders 0 9,∀c∈threeOrders 0 9,
    pairedCheck a b c:=by decide +kernel

#print axioms pairedTest

end Torus.Pencil.Fuse.Arbor
