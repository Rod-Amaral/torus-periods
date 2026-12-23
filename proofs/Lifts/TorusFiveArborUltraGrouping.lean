import TorusFiveArborUltraPlan
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}


def cell (E:Finset ι) (g:ι→ℕ) (j:ℕ) := E.filter (fun i=>g i=j)

theorem mem_cell {j:ℕ} : u∈cell E g j ↔ u∈E ∧ g u=j := mem_filter

theorem cell_sub (E:Finset ι) (g:ι→ℕ) (j:ℕ) : cell E g j⊆E :=filter_subset _ _

theorem cell_count (G:∀i∈E,g i<k) (H:∀j<k,(cell E g j).card≤n) :
    E.card≤k*n := by
  have B:E⊆(range k).biUnion (cell E g):=by
    intro i I
    exact mem_biUnion.mpr ⟨g i,mem_range.mpr (G _ I),mem_cell.mpr ⟨I,rfl⟩⟩
  apply (card_le_card B).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=range k) (f:=fun i=>(cell E g i).card)
    (g:=fun _=>n) (fun _ I=>H _ (mem_range.mp I))

theorem Perfect.paint (P:Perfect R E) (H:∀S⊆E,Clique R S → S.card≤k) :
    ∃g:ι→ℕ,(∀i∈E,g i<k) ∧ ∀S⊆E,Clique R S → Set.InjOn g S := by
  obtain ⟨C,B,A⟩:=P.ordinary.mpr H
  have F (i) (I:i∈E):∃j<k,i∈C j:=by
    by_contra! L
    have Q:=A i I
    rw [sum_eq_zero (fun j J=>ite_eq_right (L _ (mem_range.mp J)))] at Q
    exact Nat.zero_ne_one Q
  let g:=fun i=>if I:i∈E then (F i I).choose else 0
  have D (i) (I:i∈E) : g i<k ∧ i∈C (g i) := by
    simp only [g,dite_eq_left I]
    exact (F i I).choose_spec
  refine ⟨g,fun _ I=>(D _ I).1,?_⟩
  intro S L V x X y Y eq
  have W:=D _ (L X)
  rw [eq] at W
  exact coincide V (B _ W.1).2 X Y W.2 (D _ (L Y)).2

def Grouping (R:ι→ι→Prop) (E:Finset ι) (k n:ℕ) (g:ι→ℕ) :=
  (∀i∈E,g i<k) ∧ ∀j<k,∀S⊆cell E g j,Clique R S → S.card≤n

theorem Grouping.bound (H:Grouping R E k n g) (L:S⊆E) (V:Clique R S) : S.card≤k*n := by
  apply cell_count (fun i I=>H.1 i (L I))
  intro j J
  exact H.2 j J _ (filter_subset_filter _ L) (V.sub (cell_sub _ _ _))

theorem Perfect.grouping (P:Perfect R E) (N:0<n) :
    (∃g,Grouping R E k n g) ↔ ∀S⊆E,Clique R S → S.card≤k*n := by
  constructor
  · rintro ⟨g,H⟩ _ L V
    exact H.bound L V
  intro H
  obtain ⟨f,K,D⟩:=P.paint H
  refine ⟨fun i=>f i/n,⟨fun i I=>(Nat.div_lt_iff_lt_mul N).mpr (K i I),?_⟩⟩
  intro j _ S L V
  have U:=D _ (L.trans (cell_sub _ _ _)) V
  apply card_le_card_of_injOn (s:=S) (t:=range n) (fun i=>f i%n) _ _ |>.trans_eq (card_range _)
  · intro i _
    exact mem_range.mpr (Nat.mod_lt _ N)
  intro x X y Y Q
  apply U X Y
  have F:=Nat.mod_add_div (f x) n
  have G:=Nat.mod_add_div (f y) n
  have Z:f x/n=f y/n := (mem_cell.mp (L X)).2.trans (mem_cell.mp (L Y)).2.symm
  rw [Z,show f x%n=f y%n from Q] at F
  exact F.symm.trans G

end Torus.Decomposition
