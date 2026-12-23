import TorusFiveArborExtra
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def collection (n:ℕ):List Vec :=
  match n with
  | 1805 => [(3559,3559,3562)]
  | 1108 => [(19,1953,1953)]
  | 1000 => [(21,353,1953),(18,1793,1953),(18,353,1953)]
  | 1212 => [(354,354,1797)]
  | 1200 => [(0,3557,3557),(357,357,357),(357,357,1797),(354,354,357)]
  | 1211 => [(354,357,1794)]
  | 900 => [(1781,1781,1781),(21,353,353),(18,353,353)]
  | 913 => [(18,1793,1793)]
  | 914 => [(18,353,1793),(21,1793,1793),(21,353,1793)]
  | 1806 => [(3738,3738,3738)]
  | _ => []

def congruentAt (M:Map') (u:K):Prop :=
  let L:=collection (cardId M 0 0 u)
  L≠[] → arrangementOf (score M 0 0 u)∈L
instance (M:Map') (u:K):Decidable (congruentAt M u):=by unfold congruentAt;infer_instance

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem foundAt : ∀a∈Wing.available 7,∀b∈Wing.available 7,∀c∈Wing.available 7,
    within (trio a b c) 0 0 → congruentAt (trio a b c) 0:=by decide +kernel

#print axioms foundAt

end Torus.Pencil.Fuse.Arbor
