import TorusFiveArborBranchRayGridTest
namespace Torus.Pencil.Fuse.Arbor.BranchRay
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem first {f:K→K→K} {M:K→Map'} {x y:ℕ}
    (H:∀i j u,M i j u=if f i j=u then 3 else 0)
    (N:∀i,¬Function.Injective (f i)) (X:x≤9) (Y:y≤9)
    (V:fitsRow (fun i u=>childKey (M i) 3 3 u) x y (54-x-y) id):
    6≤x ∧ 6≤y ∧ ∃v,∀i j,f i j=v:=by
  choose a b W using (fun i=>shape (f i) (N i))
  have D:(fun i u=>childKey (M i) 3 3 u)=ideal a b:=by
    funext i u
    have E:M i=board (f i):=by funext j k;exact H i j k
    rw [E]
    exact (W i).1 _
  rw [D] at V
  have P:=unique a b V X Y
  have U (i:K):a i=b i:=(P i).1.trans (P i).2.symm
  have R:=(major_cost a b V X Y 0).2.2.1 (U 0)
  exact ⟨R.1,R.2.1,a 0,fun i j=>((W i).2 (U i) j).trans (P i).1⟩
end Torus.Pencil.Fuse.Arbor.BranchRay
