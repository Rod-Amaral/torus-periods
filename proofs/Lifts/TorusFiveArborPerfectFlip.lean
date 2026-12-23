import TorusFiveArborPerfectDual
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}


theorem opp_opp (R:ι→ι→Prop):Opp (Opp R)=R:=by
  funext u v
  simp [Opp]

theorem Perfect.opposite (P:Perfect R E) : Perfect (Opp R) E := by
  intro w k N B
  rw [opp_opp]
  by_contra! Z
  let A:=fun T:Finset ι=>Clique (Opp R) T ∧ (∑i∈T,w i)=k ∧ ∀i∈T,0<w i
  let F:=E.powerset.filter A
  have K (T) (J:T∈F): T⊆E ∧ A T:=by
    obtain ⟨L,M⟩:=mem_filter.mp J
    exact ⟨mem_powerset.mp L,M⟩
  have J (S) (L:S⊆E) (C:Clique R S): ∃T∈F,S.filter (fun i=>i∈T)=∅:=by
    obtain ⟨V,Y,D,H,W⟩:=Z S L C
    let T:=V.filter fun i=>0<w i
    have X:T⊆V:=filter_subset _ _
    have M:∑i∈T,w i=k:=by
      rw [←H]
      apply sum_subset X
      intro i I G
      exact Nat.eq_zero_of_le_zero (le_of_not_gt fun h=>G (mem_filter.mpr ⟨I,h⟩))
    refine ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (X.trans Y),D.sub X,M,
      fun _ I=>(mem_filter.mp I).2⟩,?_⟩
    apply eq_empty_of_forall_notMem
    intro i I
    obtain ⟨U,V⟩:=mem_filter.mp I
    have D:=W i (X V) U
    have H:=(mem_filter.mp V).2
    omega
  have H:Bound R E (freq F) (F.card-1):=by
    intro S L C
    obtain ⟨T,U,V⟩:=J S L C
    have Y:=freq_sum F S (fun _=>1)
    simp only [mul_one] at Y
    rw [Y,←sum_erase_add _ _ U,V,sum_empty,add_zero,←card_erase_of_mem U]
    have K₁:=sum_le_sum (s:=F.erase T) (fun W H=>meet_count C (K W (mem_erase.mp H).2).2.1)
    simpa using K₁
  have I:=P.product H B
  rw [freq_total (fun T Y=>⟨(K T Y).1,(K T Y).2.2.1⟩)] at I
  obtain ⟨T,U,_⟩:=J ∅ (empty_subset _) (Clique.empty _)
  have L:=card_pos.mpr (show F.Nonempty from ⟨_,U⟩)
  exact (Nat.mul_lt_mul_of_pos_right (show F.card-1<F.card by omega) N).not_ge I

end Torus.Decomposition
