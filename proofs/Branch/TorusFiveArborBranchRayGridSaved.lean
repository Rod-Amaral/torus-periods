import TorusFiveWingRows
import TorusFiveArborBranchRayGridFirst
namespace Torus.Pencil.Fuse.Arbor.BranchRay
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def saved (s:Fin 24):K→ℕ:=Wing.row ((Wing.available 7)[s.val]'(by
  change s.val<24
  exact s.isLt))

theorem saved_of_seven {f:K→ℕ} (H:registered 7 f=true):
    ∃s:Fin 24,f=saved s:=by
  obtain ⟨i,I,J⟩:=List.mem_iff_getElem.mp (contains H)
  refine ⟨⟨i,I⟩,?_⟩
  change f=Wing.row ((Wing.available 7)[i]'I)
  rw [J,decode]

theorem saved_of_six {f:K→ℕ} (H:registered 6 f=true):
    ∃s:Fin 24,s.val<12 ∧ f=saved s:=by
  obtain ⟨i,I,J⟩:=List.mem_iff_getElem.mp (contains H)
  change i<12 at I
  have E:∀s:Fin 12,saved ⟨s.val,by omega⟩=Wing.row ((Wing.available 6)[s.val]'s.isLt):=by
    intro s
    fin_cases s <;> rfl
  refine ⟨⟨i,by omega⟩,I,?_⟩
  rw [E ⟨i,I⟩]
  change f=Wing.row ((Wing.available 6)[i]'I)
  rw [J,decode]
end Torus.Pencil.Fuse.Arbor.BranchRay
