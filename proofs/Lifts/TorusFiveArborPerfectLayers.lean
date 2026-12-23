import TorusFiveArborPerfectJoin
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}


def Layers (R:ι→ι→Prop) (E:Finset ι) (w:ι→ℕ) (k:ℕ) :=
  ∃C:ℕ→Finset ι,(∀j<k,C j⊆E ∧ Clique (Opp R) (C j)) ∧
    ∀i∈E, (∑j∈range k,if i∈C j then 1 else (0:ℕ))=w i

theorem Layers.bound (D:Layers R E w k) : Bound R E w k := by
  obtain ⟨C,V,U⟩:=D
  intro S L B
  have P (j) (J:j∈range k):
      (∑i∈S,if i∈C j then 1 else (0:ℕ))≤1:=by
    rw [←sum_filter]
    exact meet_count B (V _ (mem_range.mp J)).2
  calc
    _=∑i∈S,∑j∈range k,if i∈C j then 1 else (0:ℕ) :=
      sum_congr rfl fun _ I=>(U _ (L I)).symm
    _≤∑_j∈range k,1:=by rw [sum_comm];exact sum_le_sum P
    _=k:=by simp

theorem Perfect.layers (P:Perfect R E) (B:Bound R E w k):Layers R E w k := by
  induction k generalizing w with
  | zero =>
    exact ⟨fun _=>∅,fun _ _=>⟨empty_subset _,Clique.empty _⟩,fun i I=>by
      simp [Nat.eq_zero_of_le_zero (B.vertex I)]⟩
  | succ k ih =>
    obtain ⟨T,L,D,U⟩:=P _ _ (by omega) B
    obtain ⟨C,K,V⟩:=ih (decrement B U)
    let W:=T.filter (fun i=>0<w i)
    let C₁:=fun j=>if j=k then W else C j
    refine ⟨C₁,?_,?_⟩
    · intro j J
      by_cases Z:j=k
      · rw [show C₁ j=W by simp [C₁,Z]]
        exact ⟨(filter_subset _ _).trans L,D.sub (filter_subset _ _)⟩
      rw [show C₁ j=C j by simp [C₁,Z]]
      exact K j (by omega)
    intro i I
    have X:(∑j∈range k,if i∈C₁ j then 1 else (0:ℕ))=drop w T i:=by
      rw [←V _ I]
      apply sum_congr rfl
      intro j J
      rw [show C₁ j=C j by simp [C₁,(mem_range.mp J).ne]]
    rw [sum_range_succ,X,show C₁ k=W by simp [C₁]]
    by_cases M:i∈T
    · by_cases Z:0<w i
      · simp [drop,W,M,Z,Nat.sub_add_cancel Z]
      simp [drop,W,M,Nat.eq_zero_of_le_zero (le_of_not_gt Z)]
    simp [drop,W,M]

theorem Perfect.iff (P:Perfect R E) : Layers R E w k ↔ Bound R E w k :=
  ⟨Layers.bound,P.layers⟩

theorem Perfect.ordinary (P:Perfect R E) :
    Layers R E (fun _=>1) k ↔ ∀S⊆E,Clique R S → S.card≤k :=by
  rw [P.iff]
  simp [Bound]

end Torus.Decomposition
