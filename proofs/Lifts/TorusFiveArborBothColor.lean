import TorusFiveArborBothOrder
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}

namespace Both
variable {f g:ι→ℕ}


variable {D:ι→ι→ℤ} {C:Fin k→Finset ι} {i j:Fin k}

theorem fresh (A:OrderRule R c D) (V:v∈E) (L:∀i,C i⊆S) (P:Earlier c S E)
    (D:∀x∈E,c v≤c x) (H:Best R E C v i)
    (U:T⊆E) (K:Clique R T)
    (F:i∈used R (add C v i) T) (M:i∉used R C T):
    ∀x∈T,R v x :=by
  rw [mem_used] at M
  push Not at M
  obtain ⟨x,W,N⟩:=M
  have R:=((blocks_add.mp (mem_used.mp F _ W)).resolve_left N).2
  intro y Z
  by_contra G
  obtain ⟨u,J,O⟩:=(blocks_add.mp (mem_used.mp F _ Z)).resolve_right (fun T=>G T.2)
  have YX:y≠x:=fun e=>G (e.symm ▸ R)
  exact A.path (P _ (L _ J) _ V) (D _ (U W)) (D _ (U Z)) O (K _ Z _ W YX) R
    (fun Q=>N ⟨_,J,Q⟩) G (fun Q=>H.1 ⟨_,J,Q⟩)

theorem cliqueInsert (A:OrderRule R c D) (K:Clique R T)
    (W:∀x∈T,R v x) : Clique R (insert v T) :=by
  intro x U y V N
  rcases mem_insert.mp U with rfl|U₁ <;>rcases mem_insert.mp V with rfl|V₁
  · exact False.elim (N rfl)
  · exact W _ V₁
  · exact A.swap (W _ U₁)
  exact K _ U₁ _ V₁ N

theorem advance (A:OrderRule R c D) (Q:Quota R E C)
    (V:v∈E) (L:∀i,C i⊆S) (P:Earlier c S E) (D:∀x∈E,c v≤c x)
    (H:Best R E C v i):
    Quota R (E.erase v) (add C v i) :=by
  intro T W K
  have U:=W.trans (erase_subset _ _)
  have Z:v∉T:=fun G=>notMem_erase v E (W G)
  by_cases M:used R (add C v i) T⊆used R C T
  · exact (Nat.add_le_add_left (card_le_card M) _).trans (Q T U K)
  have N:∃j∈used R (add C v i) T,j∉used R C T:=not_subset.mp M
  obtain ⟨j,J,F⟩:=N
  have e:j=i:=Classical.byContradiction fun g=>F (only J g)
  subst j
  have G:=fresh A V L P D H U K J F
  have Y₁:=Q _ (insert_subset V U) (cliqueInsert A K G)
  rw [card_insert_of_notMem Z] at Y₁
  have C₁:used R (add C v i) T ⊆ insert i (used R C (insert v T)):=by
    intro l K₁
    by_cases D:l=i
    · exact mem_insert.mpr (Or.inl D)
    exact mem_insert.mpr (Or.inr (locked H U G F (only K₁ D)))
  have C₂:=(card_le_card C₁).trans (card_insert_le _ _)
  omega

theorem color_add (A:OrderRule R c D) (H:Best R E C v i)
    (U:∀j,Clique (Opp R) (C j)) :
    ∀j,Clique (Opp R) (add C v i j) :=by
  intro j u G x L D F
  rcases mem_add.mp G with G₀|⟨rfl,rfl⟩ <;>rcases mem_add.mp L with L₀|⟨M,rfl⟩
  · exact U j u G₀ x L₀ D F
  · subst j
    exact H.1 ⟨_,G₀,F⟩
  · exact H.1 ⟨_,L₀,A.swap F⟩
  exact D rfl

theorem finish (A:OrderRule R c D) (Q:Quota R E C)
    (L:∀i,C i⊆S) (P:Earlier c S E) (W:∀i,Clique (Opp R) (C i))
    (M:∀u∈S,∃i,u∈C i) : Coloring R (S∪E) k:=by
  induction E using Finset.strongInductionOn generalizing C S with
  | _ E ih =>
    by_cases D:E.Nonempty
    · obtain ⟨v,V,H⟩:=exists_min_image E c D
      obtain ⟨i,I⟩:=chooseRule A Q V L P H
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
      have K:=ih _ (erase_ssubset V) (advance A Q V L P H I) U F (color_add A I W) R
      rwa [insert_union,←union_insert,insert_erase V] at K
    rw [not_nonempty_iff_eq_empty.mp D,union_empty]
    exact ⟨C,W,M⟩

theorem colorRule (A:OrderRule R c D) (H:∀S⊆E,Clique R S → S.card≤k) :
    Coloring R E k := by
  let C:Fin k→Finset ι:=fun _=>∅
  have Q:Quota R E C:=by
    intro T L K
    by_cases N:T.Nonempty
    · obtain ⟨v,V⟩:=N
      have Z:used R C T=∅:=by
        apply eq_empty_of_forall_notMem
        intro i I
        obtain ⟨x,X,_⟩:=mem_used.mp I _ V
        exact notMem_empty _ X
      rw [Z,card_empty,add_zero]
      exact H _ L K
    rw [not_nonempty_iff_eq_empty.mp N,card_empty,zero_add]
    simpa using card_le_univ (used R C ∅)
  have V:=finish A Q (S:=∅) (fun _=>empty_subset _) (by simp [Earlier])
    (fun _=>Clique.empty _) (by simp)
  rwa [empty_union] at V


end Both

end Threshold

end Torus.Decomposition
