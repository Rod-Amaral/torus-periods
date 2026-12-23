import TorusFiveArborLarge
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

def fullTwin := sixOrders 1 22 112
def shortTwin := sixOrders 0 111 222 ++ sixOrders 0 112 122

def twinModes (M:Map') :Prop :=
    (space M 3 3 → (∀u:K,need M 3 3 u≤6) → encode (childKey M 3 3)∈fullTwin) ∧
    ∀x y:Fin 4,x.val+y.val<6 → space M x y → (∀u:K,need M x y u≤7) →
      encode (childKey M x y)∈shortTwin ∧ ∃u:K,7≤need M x y u
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192

instance (M:Map'):Decidable (twinModes M):=by unfold twinModes;infer_instance

theorem twinTable : ∀a b c:Letter,∀s t v:K,let M:=picture a b c s t v
    thick M → twinModes M:=by decide +kernel

theorem twinsPaid : ∀a∈fullTwin,∀b∈fullTwin,∀x y:Fin 10, x.val+y.val≤27 →
    fitsRow (trio a b (0,0,0)) x y (27-x-y) id → x.val=4 ∧ y.val=4:=by decide +kernel

theorem shortPaid : ∀a∈shortTwin,∀b∈shortTwin,∀x y:Fin 10, x.val+y.val≤30 →
    fitsRow (trio a b (0,0,0)) x y (30-x-y) id → 15≤x.val+y.val:=by decide +kernel

#print axioms twinTable
#print axioms twinsPaid
#print axioms shortPaid

end Torus.Pencil.Fuse.Arbor
