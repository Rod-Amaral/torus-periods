import TorusFiveArborRetain
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def accords (s:Vec) (a b c:Bundle) (x:ℕ):Prop :=
  ∀u:K,0<row a.1 u →
    let d:=row b.1 (u+1)+row c.1 (u-1)
    let e:=row b.1 (u+2)+row c.1 (u-2)
    let f:=row b.1 u+row c.1 u
    d+x≤27 ∧ e+x≤27 ∧ shifted (row s u%100) d e f x x ∧ retains (row s u) d e f x

def rowMatch (a b c:Bundle) (x:ℕ):Prop :=∃s∈a.2,accords s a b c x

def target0 (M:Map') :Prop :=
    ∃i u:K, M i u=1806 ∧ M (i+1) u=914 ∧ M (i-1) u=914

def tight (k:ℕ):Prop:= k=913 ∨ k=914
instance (k:ℕ): Decidable (tight k):=by unfold tight;infer_instance

def target4 (M:Map') :Prop :=
   (∀u:K,24≤span (masses M) u ∧ span (masses M) u≤30) ∧
   ∃i u:K, (M i u=900 ∨ tight (M i u)) ∧ tight (M (i+1) u) ∧ tight (M (i-1) u)

def verifies (x:ℕ) (Q:Map'→Prop) :Prop :=
   ∀a∈bundles 1,orderOK a.1 → ∀b∈bundles 1,∀c∈bundles 1,
    rowMatch a b c x → rowMatch b c a x → rowMatch c a b x →
    ∀s∈a.2,accords s a b c x → ∀t∈b.2,accords t b c a x →
     ∀v∈c.2,accords v c a b x → Q (trio s t v)
set_option synthInstance.maxSize 5000
instance (s:Vec) (a b c:Bundle) (x:ℕ):Decidable (accords s a b c x):=by unfold accords;infer_instance
instance (a b c:Bundle) (x:ℕ):Decidable (rowMatch a b c x):=by unfold rowMatch;infer_instance
instance (M:Map'):Decidable (target0 M):=by unfold target0;infer_instance
instance (M:Map'):Decidable (target4 M):=by unfold target4;infer_instance
instance (x:ℕ) (Q:Map'→Prop) [DecidablePred Q]:Decidable (verifies x Q):=by
  unfold verifies;infer_instance

end Torus.Pencil.Fuse.Arbor
