import TorusFiveArborWithin
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def shortStart (M:Map') (x y:ℕ) (u i:K) :=
  token (M i u) ((x-3*beam M i u 1)/9) ((y-3*beam M i u 2)/9)
def type6 (M:Map') (x y:ℕ) (u:K) := classOf (shortStart M x y u)
def valid6 (M:Map') (x y:ℕ):Prop :=
  space M (x/3) (y/3) ∧ ∀u i:K,shortStart M x y u i≠8
def units6 (g:ℕ) := if g=666 then 9 else unitsFor g
def starts6 := threeOrders 0 666 ++ sixOrders 0 111 333 ++ sixOrders 0 113 133
def recorded6 (M:Map') (x y:ℕ):Prop:=
   encode (type6 M x y)∈starts6 ∧ ∀u:K,span M u=3*units6 (type6 M x y u)
def design6 (z:ℕ→ℤ) (p:ℤ) (x y:ℕ):Map':=fun h=>type6 (counts z h p 2) x y
def pop6 (M:Map'):Map':=fun h u=>units6 (M h u)
instance (M:Map') (x y:ℕ):Decidable (valid6 M x y):=by unfold valid6;infer_instance
instance (M:Map') (x y:ℕ):Decidable (recorded6 M x y):=by unfold recorded6;infer_instance

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192


def shortCheck (x y:ℕ) := ∀a b c d e f:K,valid6 (panel a b c d e f) x y →
   recorded6 (panel a b c d e f) x y

theorem shortLeft : shortCheck 18 27:=by unfold shortCheck;decide +kernel
theorem shortRight : shortCheck 27 18:=by unfold shortCheck;decide +kernel

#print axioms shortLeft
#print axioms shortRight

end Torus.Pencil.Fuse.Arbor
