import TorusFiveArborPay
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def grant (x y m n a b k t:ℕ) : Prop :=
   a≤x ∧ b≤y ∧ (k≠0 →
     x+y+t+3*cost4 k ((x-a)/3) ((y-b)/3)≤m) ∧ (n≠0)
instance (x y m n a b k t:ℕ):Decidable (grant x y m n a b k t):=by unfold grant;infer_instance

def pays (f g h:K→ℕ) (x y m:ℕ) (k:ℕ→ℕ) : Prop :=
  ∀u:K,0<f u → grant x y m (f u) (g (u+1)+h (u-1)) (g (u+2)+h (u-2)) (k (f u)) (g u+h u)
instance (f g h:K→ℕ) (x y m:ℕ) (k:ℕ→ℕ):Decidable (pays f g h x y m k):=by
  unfold pays;infer_instance

def heavyCost (n:ℕ) := if n=9 then 1 else if n=4 then 2 else 0
def heavyCheck (a b c:Vec):Prop :=
  ∀x y:Fin 28,pays (row a) (row b) (row c) x y 81 heavyCost →
   pays (row b) (row c) (row a) x y 81 heavyCost →
   pays (row c) (row a) (row b) x y 81 heavyCost → False
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192

instance (a b c:Vec):Decidable (heavyCheck a b c):=by unfold heavyCheck;infer_instance

theorem heavyTest : ∀a∈threeOrders 9 0,∀b∈sixOrders 0 4 5,∀c∈sixOrders 0 4 5,
    heavyCheck a b c:=by decide +kernel

#print axioms heavyTest

end Torus.Pencil.Fuse.Arbor
