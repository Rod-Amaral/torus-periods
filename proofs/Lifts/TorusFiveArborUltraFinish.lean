import TorusFiveArborUltraQuota
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}

variable {C:Fin k→Finset ι} {i j:Fin k}


def Coloring (R:ι→ι→Prop) (E:Finset ι) (k:ℕ) :=
  ∃D:Fin k→Finset ι,(∀i,Clique (Opp R) (D i)) ∧ ∀u∈E,∃i,u∈D i

theorem finish (A:Tree X) (B:Tree Y) (Q:Quota (Conflict X Y c) E C)
    (L:∀i,C i⊆S) (P:Earlier c S E) (W:∀i,Clique (Opp (Conflict X Y c)) (C i))
    (M:∀u∈S,∃i,u∈C i) : Coloring (Conflict X Y c) (S∪E) k:=by
  induction E using Finset.strongInductionOn generalizing C S with
  | _ E ih =>
    by_cases D:E.Nonempty
    · obtain ⟨v,V,H⟩:=exists_min_image E c D
      obtain ⟨i,I⟩:=choose A B Q V L P H
      have U:∀j,add C v i j⊆insert v S:=by
        intro j u K
        rcases mem_add.mp K with R|⟨_,rfl⟩
        · exact mem_insert.mpr (Or.inr (L _ R))
        exact mem_insert_self _ _
      have F:Earlier c (insert v S) (E.erase v):=by
        intro x K y G
        rcases mem_insert.mp K with rfl|R
        · exact H _ (mem_erase.mp G).2
        exact P _ R _ (mem_erase.mp G).2
      have R:∀u∈insert v S,∃j,u∈add C v i j:=by
        intro u K
        rcases mem_insert.mp K with rfl|R
        · exact ⟨i,mem_add.mpr (Or.inr ⟨rfl,rfl⟩)⟩
        obtain ⟨j,J⟩:=M _ R
        exact ⟨j,mem_add.mpr (Or.inl J)⟩
      have K:=ih _ (erase_ssubset V) (Q.more A B V L P H I) U F (color_add A B I W) R
      rwa [insert_union,←union_insert,insert_erase V] at K
    rw [not_nonempty_iff_eq_empty.mp D,union_empty]
    exact ⟨C,W,M⟩

theorem color (A:Tree X) (B:Tree Y) (H:∀S⊆E,Clique (Conflict X Y c) S → S.card≤k) :
    Coloring (Conflict X Y c) E k := by
  let C:Fin k→Finset ι:=fun _=>∅
  have Q:Quota (Conflict X Y c) E C:=by
    intro T L K
    by_cases N:T.Nonempty
    · obtain ⟨v,V⟩:=N
      have Z:used (Conflict X Y c) C T=∅:=by
        apply eq_empty_of_forall_notMem
        intro i I
        obtain ⟨x,X,_⟩:=mem_used.mp I _ V
        exact notMem_empty _ X
      rw [Z,card_empty,add_zero]
      exact H _ L K
    rw [not_nonempty_iff_eq_empty.mp N,card_empty,zero_add]
    simpa using card_le_univ (used (Conflict X Y c) C ∅)
  have V:=finish A B Q (S:=∅) (fun _=>empty_subset _) (by simp [Earlier])
    (fun _=>Clique.empty _) (by simp)
  rwa [empty_union] at V

end Threshold

end Torus.Decomposition
