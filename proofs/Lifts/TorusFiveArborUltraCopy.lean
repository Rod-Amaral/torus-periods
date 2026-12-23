import TorusFiveArborUltraFinish
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}

variable {C:Fin k→Finset ι} {i j:Fin k}


theorem Coloring.hit (H:Coloring R E k) (N:0<k) :
    ∃T⊆E,Clique (Opp R) T ∧ ∀S⊆E,Clique R S → S.card=k → ∃u∈S,u∈T := by
  obtain ⟨C,B,P⟩:=H
  let i:Fin k:=⟨0,N⟩
  let T:=E.filter fun u=>u∈C i
  have K:T⊆C i:=fun _ U=>(mem_filter.mp U).2
  refine ⟨T,filter_subset _ _,(B i).sub K,?_⟩
  intro S L A Q
  by_contra! Z
  let g:=fun u=>if M:u∈S then Classical.choose (P u (L M)) else i
  have G (u) (U:u∈S):u∈C (g u):=by
    simp only [g,dite_eq_left U]
    exact Classical.choose_spec (P u (L U))
  have D:S.card≤(univ.erase i).card:=by
    apply card_le_card_of_injOn g
    · intro u U
      have W:=G u U
      exact mem_erase.mpr ⟨fun F=>Z _ U (mem_filter.mpr ⟨L U,F ▸ W⟩),mem_univ _⟩
    intro u U v V M
    have H:=G u U
    rw [M] at H
    exact coincide A (B _) U V H (G _ V)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at D
  omega

noncomputable def copies (E:Finset ι) (w:ι→ℕ):Finset (ι×ℕ) :=
  E.biUnion fun i=>(range (w i)).image (fun j=>(i,j))

theorem mem_copies {z:ι×ℕ}:z∈copies E w ↔ z.1∈E ∧ z.2<w z.1 :=by
  rcases z with ⟨a,b⟩
  simp [copies]

theorem copies_card (E:Finset ι) (w:ι→ℕ) : (copies E w).card = ∑i∈E,w i := by
  unfold copies
  rw [card_biUnion]
  · apply sum_congr rfl
    intro u _
    rw [card_image_of_injective,card_range]
    exact fun _ _ H=>congrArg Prod.snd H
  intro x _ y _ N
  apply disjoint_left.mpr
  intro z X Y
  obtain ⟨a,_,rfl⟩:=mem_image.mp X
  obtain ⟨b,_,T⟩:=mem_image.mp Y
  exact N (congrArg Prod.fst T.symm)

end Threshold

end Torus.Decomposition
