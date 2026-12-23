import TorusFiveArborPerfectParts
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable [DecidableEq κ] {f:ι→κ} {B:κ→κ→Prop} {V:Finset κ}

variable {M:κ→Finset ι} {b:κ→ℕ}


theorem Between.project (D:Between R E f B) (L:S⊆E) (C:Clique R S):
    Clique B (S.image f) := by
  intro i I j J N
  obtain ⟨x,X,rfl⟩:=mem_image.mp I
  obtain ⟨y,Y,rfl⟩:=mem_image.mp J
  exact (D _ (L X) _ (L Y) N).mp (C _ X _ Y (ne_of_apply_ne f N))

theorem Maxima.tight (F:Maxima w R E f M b) (D:Between R E f B) (Q:Bound R E w k)
    (L:S⊆E) (C:Clique R S) (A:∑i∈S,w i=k):
    (∑j∈S.image f,b j)=k ∧ ∀j∈S.image f,(∑i∈part S f j,w i)=b j := by
  have H (j:κ) (_:j∈S.image f): (∑i∈part S f j,w i)≤b j :=
    (F j).2.2.2 _ (filter_subset_filter _ L) (C.sub (filter_subset _ _))
  have U:=F.outer D Q (S.image f) (Subset.refl _) (D.project L C)
  have Z:∑j∈S.image f,∑i∈part S f j,w i=k:=
    (sum_fiberwise_of_maps_to (fun i (I:i∈S)=>mem_image_of_mem f I) w).trans A
  refine ⟨le_antisymm U (Z.symm.trans_le (sum_le_sum H)),?_⟩
  intro j J
  by_contra K
  have V:=sum_lt_sum H ⟨j,J,lt_of_le_of_ne (H j J) K⟩
  omega

theorem Perfect.take (P:Perfect R E) (Q:Bound R E w k) :
    ∃T⊆E,Clique (Opp R) T ∧ ∀S⊆E,Clique R S → (∑i∈S,w i)=k → 0<k →
      ∃i∈S,i∈T ∧ 0<w i := by
  by_cases K:0<k
  · obtain ⟨T,L,C,W⟩:=P _ _ K Q
    exact ⟨T,L,C,fun S Y D U _=>W S Y D U⟩
  exact ⟨∅,empty_subset _,Clique.empty _,fun _ _ _ _ H=>False.elim (K H)⟩

end Torus.Decomposition
