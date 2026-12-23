import TorusFiveArborCollection
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem lookup7 {R:K→ℕ} (H:LegalRows R M) (P:within M 0 0)
    (Q:classOf R=777) (u:K):congruentAt M u:=by
  obtain ⟨i,X,Y,Z⟩:=layout777.recover H Q
  have E (j:K):R j=7:=by
    have D:=mem_univ j
    rw [(Group.trio i).1] at D
    simp only [mem_insert,mem_singleton] at D
    rcases D with rfl|rfl|rfl <;> assumption
  have V (j:K):encode (shiftCols M u j)∈Wing.available 7:=by
    rw [←E j]
    exact contains (registered_shift (H j) u)
  have D:=foundAt _ (V 0) _ (V 1) _ (V 2)
  have T (M:Map'):trio (encode (M 0)) (encode (M 1)) (encode (M 2))=M:=by
    funext j
    unfold trio
    rw [decode,decode,decode]
    rcases digits j with rfl|rfl|rfl <;> rfl
  rw [T] at D
  have F:=D (P.cols u)
  have W:score (shiftCols M u) 0 0 0=score M 0 0 u:=by
    funext j
    simp only [score,beam,loadMap,shiftCols,zero_add,add_zero,sub_eq_add_neg,add_comm]
  unfold congruentAt cardId at F ⊢
  simp only [W,span,loadMap,shiftCols,zero_add] at F
  exact F

#print axioms lookup7

end Torus.Pencil.Fuse.Arbor
