import TorusFiveArborBothPath
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}

namespace Both
variable {f g:ι→ℕ}


structure OrderRule (R:ι→ι→Prop) (c:ι→ℕ) (D:ι→ι→ℤ) : Prop where
  swap : ∀{u v},R u v → R v u
  path : ∀{u v x y}, c u≤c v → c v≤c x → c v≤c y →
    R u y → R y x → R v x → ¬R u x → ¬R v y → ¬R u v → False
  nest : ∀{u v x y}, c u≤c v → c y≤c v → c v≤c x → R v x →
    ¬ R u v → ¬ R y v → R u x → D u v≤D y v → R y x

theorem rule (A:Tree X) (B:Tree Y) (J:Joint c f g) :
    OrderRule (Edge X Y f g) c (fun u v=>(Y u v:ℤ)-f u) := by
  refine ⟨fun h=>symmetry A B h,fun {_ _ _ _}=>noPath A B J,?_⟩
  intro u v x y U V W H K L P Z
  have Q:=close A B J U W P H K
  exact capture A B J V W H L (by omega)

variable {D:ι→ι→ℤ} {C:Fin k→Finset ι} {i j:Fin k}

theorem chooseRule (A:OrderRule R c D) (Q:Quota R E C)
    (V:v∈E) (L:∀i,C i⊆S) (P:Earlier c S E) (W₁:∀x∈E,c v≤c x) :
    ∃i,Best R E C v i := by
  let T:=S.filter fun u=>∃i:Fin k,u∈C i ∧ ¬Blocks R C i v
  by_cases W:T.Nonempty
  · obtain ⟨u,U,H⟩:=exists_max_image T (fun y=>D y v) W
    obtain ⟨G,i,I,K⟩:=mem_filter.mp U
    refine ⟨i,K,?_⟩
    rintro j J x Z F ⟨w,M,N⟩
    exact ⟨u,I,A.nest (P _ (L j M) v V) (P _ G _ V) (W₁ x Z) F
      (fun Q=>J ⟨w,M,Q⟩) (fun Q=>K ⟨u,I,Q⟩) N (H w (mem_filter.mpr ⟨L j M,j,M,J⟩))⟩
  obtain ⟨i,I⟩:=Q.room V
  refine ⟨i,I,?_⟩
  rintro j J _ _ _ ⟨w,M,_⟩
  exact False.elim (W ⟨w,mem_filter.mpr ⟨L j M,j,M,J⟩⟩)


end Both

end Threshold

end Torus.Decomposition
