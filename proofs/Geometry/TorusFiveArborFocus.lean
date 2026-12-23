import TorusFiveArborWithin
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem Level.valid (H:Level z B C p): AllowedDesign (design z p):=by
  intro h u L x y
  obtain ⟨X,Y⟩:=H.priceAt h u L
  exact ⟨X,Y,rule_7 (H.rows h u) (H.withinAt h u) X Y⟩

theorem Level.startingAt (H:Level z B C p) (h:K):
    encode (design z p h)∈starts:=by
  apply starting (H.shapes7 h).1
  intro u
  have Q:=H.rows h u
  exact (show ∀a b c:Fin 8,key a b c≤777 by decide +kernel) ⟨_,Q.small 0⟩ ⟨_,Q.small 1⟩ ⟨_,Q.small 2⟩

theorem Level.location (H:Level z B C p):
    ∃u:K,focus (scene (design z p) u):=by
  have P:mainColumn starts:=combined (combined (combined (combined (combined (combined main0 main1) main2) main3) main4) main5) main6
  have W:=P _ (H.startingAt 0) _ (H.startingAt 1) _ (H.startingAt 2)
  have D (M:Map'):trio (encode (M 0)) (encode (M 1)) (encode (M 2))=M:=by
    funext j
    unfold trio
    rw [decode,decode,decode]
    rcases digits j with rfl|rfl|rfl <;> rfl
  rw [D] at W
  exact W H.valid

#print axioms Level.location

end Torus.Pencil.Fuse.Arbor
