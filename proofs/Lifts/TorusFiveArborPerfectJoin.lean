import TorusFiveArborPerfectPeak
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable [DecidableEq κ] {f:ι→κ} {B:κ→κ→Prop} {V:Finset κ}


theorem combine [Fintype κ] (D:Between R E f B) (P:Perfect B univ)
    (Q:∀j,Perfect R (part E f j)) : Perfect R E := by
  intro w k N H
  obtain ⟨M,b,F⟩:=maxima w R E f
  obtain ⟨T,_,I,V⟩:=P _ _ N (F.outer D H)
  choose W L C Y using fun j=>(Q j).take (F j).2.2.2
  let Z:=E.filter fun i=>f i∈T ∧ i∈W (f i)
  refine ⟨Z,filter_subset _ _,?_,?_⟩
  · intro x X y U A G
    obtain ⟨X₁,X₂,X₃⟩:=mem_filter.mp X
    obtain ⟨Y₁,Y₂,Y₃⟩:=mem_filter.mp U
    by_cases R:f x=f y
    · rw [R] at X₃
      exact C _ _ X₃ _ Y₃ A G
    exact I _ X₂ _ Y₂ R ((D _ X₁ _ Y₁ R).mp G)
  intro S S₁ S₂ S₃
  obtain ⟨U,J⟩:=F.tight D H S₁ S₂ S₃
  obtain ⟨j,jS,jT,B⟩:=V _ (subset_univ _) (D.project S₁ S₂) U
  obtain ⟨x,X,X₁,X₂⟩:=Y j _ (filter_subset_filter _ S₁)
    (S₂.sub (filter_subset _ _)) (J j jS) B
  obtain ⟨X,K⟩:=mem_filter.mp X
  exact ⟨x,X,mem_filter.mpr ⟨S₁ X,by rw [K];exact ⟨jT,X₁⟩⟩,X₂⟩

theorem plain (I:Clique (Opp R) E) : Perfect R E := by
  intro w k N _B
  refine ⟨E,Subset.refl _,I,?_⟩
  intro S L _ W
  obtain ⟨u,U,Y⟩:=exists_ne_zero_of_sum_ne_zero (show ∑i∈S,w i≠0 by omega)
  exact ⟨u,U,L U,Nat.pos_of_ne_zero Y⟩

theorem complete (C:Clique R E) : Perfect R E := by
  have K:Clique (Opp (Opp R)) E:=by rw [opp_opp];exact C
  have D:=(plain K).opposite
  rwa [opp_opp] at D

end Torus.Decomposition
