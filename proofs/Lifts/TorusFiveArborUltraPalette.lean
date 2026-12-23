import TorusFiveArborUltraPath
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}

variable {C:Fin k→Finset ι} {i j:Fin k}


def Blocks (R:ι→ι→Prop) (C:Fin k→Finset ι) (i:Fin k) (v:ι) :=
  ∃u∈C i,R u v

noncomputable def used (R:ι→ι→Prop) (C:Fin k→Finset ι) (T:Finset ι) :=
  univ.filter fun i=>∀v∈T,Blocks R C i v

def Quota (R:ι→ι→Prop) (E:Finset ι) (C:Fin k→Finset ι) :=
  ∀T⊆E,Clique R T → T.card+(used R C T).card≤k

def Earlier (c:ι→ℕ) (S E:Finset ι) :=
  ∀u∈S,∀v∈E,c u≤c v

def Best (R:ι→ι→Prop) (E:Finset ι) (C:Fin k→Finset ι) (v:ι) (i:Fin k):Prop :=
  ¬Blocks R C i v ∧
  ∀j:Fin k,¬Blocks R C j v → ∀x∈E,R v x → Blocks R C j x → Blocks R C i x

theorem mem_used : i∈used R C T ↔ ∀v∈T,Blocks R C i v:=by
  simp [used]

theorem Quota.room (Q:Quota R E C) (V:v∈E) : ∃i,¬Blocks R C i v:=by
  by_contra! L
  have B:=Q _ (singleton_subset_iff.mpr V) (Clique.one R v)
  have H:used R C {v}=univ:=by
    ext x
    simp [mem_used,L]
  rw [card_singleton,H,card_univ,Fintype.card_fin] at B
  omega

theorem choose (A:Tree X) (B:Tree Y) (Q:Quota (Conflict X Y c) E C)
    (V:v∈E) (L:∀i,C i⊆S) (P:Earlier c S E) (D:∀x∈E,c v≤c x) :
    ∃i,Best (Conflict X Y c) E C v i := by
  let R:=Conflict X Y c
  let T:=S.filter fun u=>∃i:Fin k,u∈C i ∧ ¬Blocks R C i v
  by_cases W:T.Nonempty
  · obtain ⟨u,U,H⟩:=exists_max_image T (fun y=>Y y v) W
    obtain ⟨G,i,I,K⟩:=mem_filter.mp U
    refine ⟨i,K,?_⟩
    rintro j J x Z F ⟨w,M,N⟩
    have d:=D x Z
    have R₀:=close A B (P _ (L j M) v V) d N F (fun Q=>J ⟨w,M,Q⟩)
    have R₁:=H w (mem_filter.mpr ⟨L j M,j,M,J⟩)
    exact ⟨u,I,capture A B (P _ G _ V) d F (fun Q=>K ⟨u,I,Q⟩) (R₀.trans R₁)⟩
  obtain ⟨i,I⟩:=Q.room V
  refine ⟨i,I,?_⟩
  rintro j J _ _ _ ⟨w,M,_⟩
  exact False.elim (W ⟨w,mem_filter.mpr ⟨L j M,j,M,J⟩⟩)

end Threshold

end Torus.Decomposition
