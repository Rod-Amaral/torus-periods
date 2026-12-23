import TorusFiveWingBundles
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def cooperate (a b c:Bundle):Prop :=
  ∃s∈a.2,∀u:K,0<row a.1 u →
    let x:=row b.1 (u+1)+row c.1 (u-1)
    let y:=row b.1 (u+2)+row c.1 (u-2)
    x≤27 ∧ y≤27 ∧ safety (row s u%100) x y (row b.1 u+row c.1 u)

set_option synthInstance.maxSize 5000
instance (a b c:Bundle):Decidable (cooperate a b c):=by unfold cooperate;infer_instance

def orderOK (v:Vec):Prop:=v.1≤v.2.1 ∧ v.2.1≤v.2.2
instance (v:Vec):Decidable (orderOK v):=by unfold orderOK;infer_instance

def separate (a:Bundle) (n:ℕ) : Prop:=∀b∈bundles n,∀c∈bundles n,
    cooperate a b c → cooperate b c a → cooperate c a b → False
instance (a:Bundle) (n:ℕ):Decidable (separate a n):=by unfold separate;infer_instance

def disconnected (m n:ℕ):Prop :=
  ∀a∈bundles m,orderOK a.1 → separate a n
instance (m n:ℕ):Decidable (disconnected m n):=by unfold disconnected;infer_instance

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem join62 : disconnected 6 2:=by decide +kernel
theorem join37 : disconnected 3 7:=by decide +kernel
theorem join84 : disconnected 8 4:=by decide +kernel
theorem join95 : disconnected 9 5:=by decide +kernel

#print axioms join62
#print axioms join37
#print axioms join84
#print axioms join95

end Torus.Pencil.Fuse.Wing
