import TorusFiveArborBranchRayGridFork
namespace Torus.Pencil.Fuse.Arbor.BranchRay
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem second (X:x=2 ∨ x=3) (Y:y=2 ∨ y=3)
    (V:∀j:K,∃g:K→K,Active g ∧ ¬Function.Injective g ∧ ∀u,M j u=#(univ.filter fun k=>g k=u))
    (W:∀j u,0<M j u→beam M j u 1≤x ∧ beam M j u 2≤y):
    ∃s:Fin 24,(s.val<12 ∨ (x=3 ∧ y=3)) ∧ childKey M x y=saved s:=by
  have E:=second_registered (x:=x) (y:=y) (by omega) (by omega) V W
  by_cases Q:x=3 ∧ y=3
  · rw [show token 9 x y=7 by rw [Q.1,Q.2];decide] at E
    obtain ⟨s,U⟩:=saved_of_seven E
    exact ⟨s,.inr Q,U⟩
  have J:token 9 x y=6:=by
    rcases X with rfl|rfl <;> rcases Y with rfl|rfl <;> first | decide | exact (Q ⟨rfl,rfl⟩).elim
  rw [J] at E
  obtain ⟨s,P,U⟩:=saved_of_six E
  exact ⟨s,.inl P,U⟩
end Torus.Pencil.Fuse.Arbor.BranchRay
