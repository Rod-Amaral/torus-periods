import TorusFiveArborUltraPalette
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}

variable {C:Fin k→Finset ι} {i j:Fin k}


noncomputable def add (C:Fin k→Finset ι) (v:ι) (i j:Fin k):Finset ι :=
  if j=i then insert v (C i) else C j

theorem mem_add : u∈add C v i j ↔ u∈C j ∨ (j=i ∧ u=v) :=by
  by_cases K:j=i
  · subst j;simp [add,or_comm]
  simp [add,K]

theorem blocks_add : Blocks R (add C v i) j x ↔ Blocks R C j x ∨ (j=i ∧ R v x) := by
  constructor
  · rintro ⟨u,U,H⟩
    rcases mem_add.mp U with L|⟨D,rfl⟩
    · exact Or.inl ⟨_,L,H⟩
    exact Or.inr ⟨D,H⟩
  rintro (⟨u,U,H⟩|⟨D,H⟩)
  · exact ⟨_,mem_add.mpr (Or.inl U),H⟩
  exact ⟨v,mem_add.mpr (Or.inr ⟨D,rfl⟩),H⟩

theorem only (J:j∈used R (add C v i) T) (D:j≠i):j∈used R C T:=by
  exact mem_used.mpr fun x X=>(blocks_add.mp (mem_used.mp J x X)).resolve_right
    (fun H=>D H.1)

theorem fresh (A:Tree X) (B:Tree Y) (V:v∈E) (L:∀i,C i⊆S) (P:Earlier c S E)
    (D:∀x∈E,c v≤c x) (H:Best (Conflict X Y c) E C v i)
    (U:T⊆E) (K:Clique (Conflict X Y c) T)
    (F:i∈used (Conflict X Y c) (add C v i) T) (M:i∉used (Conflict X Y c) C T):
    ∀x∈T,Conflict X Y c v x :=by
  rw [mem_used] at M
  push Not at M
  obtain ⟨x,W,N⟩:=M
  have R:=((blocks_add.mp (mem_used.mp F _ W)).resolve_left N).2
  intro y Z
  by_contra G
  obtain ⟨u,J,O⟩:=(blocks_add.mp (mem_used.mp F _ Z)).resolve_right (fun T=>G T.2)
  have YX:y≠x:=fun e=>G (e.symm ▸ R)
  exact noPath A B (P _ (L _ J) _ V) (D _ (U W)) (D _ (U Z)) O (K _ Z _ W YX) R
    (fun Q=>N ⟨_,J,Q⟩) G (fun Q=>H.1 ⟨_,J,Q⟩)

theorem locked (H:Best R E C v i) (U:T⊆E) (W:∀x∈T,R v x)
    (M:i∉used R C T) : used R C T⊆used R C (insert v T) :=by
  intro j J
  have K:=mem_used.mp J
  have B:Blocks R C j v:=by
    by_contra Z
    exact M (mem_used.mpr fun x X=>H.2 j Z x (U X) (W _ X) (K _ X))
  apply mem_used.mpr
  intro x X
  rcases mem_insert.mp X with rfl|Q
  · exact B
  exact K _ Q

end Threshold

end Torus.Decomposition
