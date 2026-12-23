import TorusFiveArborBans
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def clears6 (M:Map') :Prop:=∀h u:K,0<units6 (M h u) →
  beam (pop6 M) h u 1≤9 ∧ beam (pop6 M) h u 2≤9 ∧
  pass6 (M h u) (9-beam (pop6 M) h u 1) (9-beam (pop6 M) h u 2)
    (48-beam (pop6 M) h u 0)
def kind6 (M:Map') (h u:K) (g x y m:ℕ):Prop :=
  M h u=g ∧ 9-beam (pop6 M) h u 1=x ∧ 9-beam (pop6 M) h u 2=y ∧ 48-beam (pop6 M) h u 0=m
def either6 (M:Map') (h u:K):Prop:=kind6 M h u 666 5 9 34 ∨ kind6 M h u 666 9 5 34
def target6 (M:Map') :Prop :=
  ∃u:K,(∀h:K,kind6 M h u 666 9 9 30) ∨
     (∃h:K,kind6 M h u 133 9 9 30 ∧ either6 M (h+1) u ∧ either6 M (h-1) u)

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192

instance (M:Map'):Decidable (clears6 M):=by unfold clears6;infer_instance
instance (M:Map') (h u:K) (g x y m:ℕ):Decidable (kind6 M h u g x y m):=by unfold kind6;infer_instance
instance (M:Map') (h u:K):Decidable (either6 M h u):=by unfold either6;infer_instance
instance (M:Map'):Decidable (target6 M):=by unfold target6;infer_instance

theorem shortList:∀a∈starts6,∀b∈starts6,∀c∈starts6,
    clears6 (trio a b c) → target6 (trio a b c):=by decide +kernel

theorem Ordinary.target (H:Ordinary z B C p x y):
    target6 (design6 z p x y):=by
  let M:=design6 z p x y
  have E:clears6 M:=by
    intro h u L
    obtain ⟨A,D⟩:=H.priceAt h u L
    exact ⟨A,D,passRule (H.rows h u) (H.price h u)⟩
  have W:=shortList _ (H.shapes6 0).1 _ (H.shapes6 1).1 _ (H.shapes6 2).1
  change clears6 (trio (encode (M 0)) (encode (M 1)) (encode (M 2))) →
    target6 (trio (encode (M 0)) (encode (M 1)) (encode (M 2))) at W
  have G:trio (encode (M 0)) (encode (M 1)) (encode (M 2))=M:=by
    funext h u
    rcases digits h with rfl|rfl|rfl <;> rcases digits u with rfl|rfl|rfl <;> rfl
  rw [G] at W
  exact W E

#print axioms Ordinary.target

end Torus.Pencil.Fuse.Arbor
