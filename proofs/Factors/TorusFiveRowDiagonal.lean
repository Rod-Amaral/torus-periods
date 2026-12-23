import TorusFiveRowDigit
namespace Torus.RowGraph
open Finset
variable {p t : ℕ} [Fact p.Prime] {I D : Type} [Fintype I] [Fintype D]
local notation "F" => ZMod p

/-- A diagonal matrix with nonzero diagonal written as a sum of a matrix
of small row space and a matrix of small column space. -/
theorem diagonal_size (A B : I → I → F) (u v : D → I → F)
    (left : ∀ i, A i ∈ Submodule.span F (Set.range u))
    (right : ∀ j, B j ∈ Submodule.span F (Set.range v))
    (diag : ∀ i, A i i+B i i≠0)
    (cancel : ∀ i j, i≠j → A i j+B j i=0) :
    Fintype.card I ≤ 2*Fintype.card D := by
  classical
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun F).mp (right j)
  let w : D ⊕ D → I → F := Sum.elim u (fun k j => c j k)
  let V := Submodule.span F (Set.range w)
  have incl : Submodule.span F (Set.range u) ≤ V := by
    refine Submodule.span_mono ?_
    rintro _ ⟨k,rfl⟩
    exact ⟨Sum.inl k,rfl⟩
  have full : V = ⊤ := by
    apply top_unique
    rw [←(Pi.basisFun F I).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [Pi.basisFun_apply]
    change Pi.single i (1 : F) ∈ V
    apply (V.smul_mem_iff (diag i)).mp
    have e : (A i i+B i i) • Pi.single i (1:F) =
        A i + ∑ k, v k i • w (Sum.inr k) := by
      funext j
      have g : (∑ k, v k i • w (Sum.inr k)) j=B j i := by
        simp only [←hc j,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        exact sum_congr rfl (fun k _ => mul_comm _ _)
      rw [Pi.add_apply,g,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
      by_cases ne : i=j
      · simp [ne]
      rw [ite_eq_right (Ne.symm ne),mul_zero,cancel i j ne]
    rw [e]
    exact V.add_mem (incl (left i)) (V.sum_mem fun k _ => V.smul_mem _
      (Submodule.subset_span ⟨Sum.inr k,rfl⟩))
  have b := finrank_le_of_span_eq_top (v:=w) full
  simpa only [Module.finrank_pi,Fintype.card_sum,two_mul] using b

#print axioms diagonal_size
end Torus.RowGraph
