import TorusFiveArborUltraNew
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}

variable {C:Fin k→Finset ι} {i j:Fin k}


theorem cliqueInsert (A:Tree X) (B:Tree Y) (K:Clique (Conflict X Y c) T)
    (W:∀x∈T,Conflict X Y c v x) : Clique (Conflict X Y c) (insert v T) :=by
  intro x U y V N
  rcases mem_insert.mp U with rfl|U₁ <;>rcases mem_insert.mp V with rfl|V₁
  · exact False.elim (N rfl)
  · exact W _ V₁
  · exact symmetry A B (W _ U₁)
  exact K _ U₁ _ V₁ N

theorem Quota.more (A:Tree X) (B:Tree Y) (Q:Quota (Conflict X Y c) E C)
    (V:v∈E) (L:∀i,C i⊆S) (P:Earlier c S E) (D:∀x∈E,c v≤c x)
    (H:Best (Conflict X Y c) E C v i):
    Quota (Conflict X Y c) (E.erase v) (add C v i) :=by
  let R:=Conflict X Y c
  intro T W K
  have U:=W.trans (erase_subset _ _)
  have Z:v∉T:=fun G=>notMem_erase v E (W G)
  by_cases M:used R (add C v i) T⊆used R C T
  · exact (Nat.add_le_add_left (card_le_card M) _).trans (Q T U K)
  have N:∃j∈used R (add C v i) T,j∉used R C T:=not_subset.mp M
  obtain ⟨j,J,F⟩:=N
  have e:j=i:=Classical.byContradiction fun g=>F (only J g)
  subst j
  have G:=fresh A B V L P D H U K J F
  have Y₁:=Q _ (insert_subset V U) (cliqueInsert A B K G)
  rw [card_insert_of_notMem Z] at Y₁
  have C₁:used R (add C v i) T ⊆ insert i (used R C (insert v T)):=by
    intro l K₁
    by_cases D:l=i
    · exact mem_insert.mpr (Or.inl D)
    exact mem_insert.mpr (Or.inr (locked H U G F (only K₁ D)))
  have C₂:=(card_le_card C₁).trans (card_insert_le _ _)
  unfold R at C₂
  omega

theorem color_add (A:Tree X) (B:Tree Y) (H:Best (Conflict X Y c) E C v i)
    (U:∀j,Clique (Opp (Conflict X Y c)) (C j)) :
    ∀j,Clique (Opp (Conflict X Y c)) (add C v i j) :=by
  intro j u G x L D F
  rcases mem_add.mp G with G₀|⟨rfl,rfl⟩ <;>rcases mem_add.mp L with L₀|⟨M,rfl⟩
  · exact U j u G₀ x L₀ D F
  · subst j
    exact H.1 ⟨_,G₀,F⟩
  · exact H.1 ⟨_,L₀,symmetry A B F⟩
  exact D rfl

end Threshold

end Torus.Decomposition
