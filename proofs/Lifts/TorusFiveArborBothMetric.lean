import TorusFiveArborBothPerfect
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}

namespace Both
variable {f g:ι→ℕ}


structure FourPoint (d:ι→ι→ℕ) : Prop where
  swap : ∀u v,d u v=d v u
  zero : ∀u,d u u=0
  tri : ∀u v w,d u w≤d u v+d v w
  four : ∀u v w r,d u w+d v r ≤ max (d u v+d w r) (d u r+d v w)

def common (d:ι→ι→ℕ) (r u v:ι) := d u r + d v r - d u v

theorem FourPoint.lower (A:FourPoint X) (r u v:ι) : X u v ≤ X u r+X v r:=by
  rw [A.swap v]
  exact A.tri _ _ _

theorem FourPoint.tree (A:FourPoint X) (r:ι) : Tree (common X r) :=by
  constructor
  · intro u v
    unfold common
    rw [A.swap u v,add_comm]
  intro u v w
  have B:=A.four u v w r
  have P:=A.lower r u v
  have Q:=A.lower r v w
  have H:=A.lower r u w
  unfold common
  omega

theorem dominates (A:FourPoint X) (B:FourPoint Y) (E:Finset ι) :
    Perfect (fun u v=>Y u v≤X u v) E := by
  by_cases T:E.Nonempty
  · obtain ⟨r,_⟩:=T
    let d:=E.sup fun i=>X i r
    let c:=fun i=>Y i r+d-X i r
    let F:=common X r
    let G:=fun i j=>common Y r i j + (d+d)
    have H (i) (I:i∈E) : X i r≤d:=le_sup (f:=fun i=>X i r) I
    have Q (u) (U:u∈E) (v) (V:v∈E) : F u v+c u+c v ≤ G u v ↔ Y u v≤X u v:=by
      have P:=A.lower r u v
      have W:=B.lower r u v
      have L:=H _ U
      have M:=H _ V
      dsimp [F,G,common,c]
      omega
    exact transfer (sum_perfect (A.tree r) (scaled (B.tree r) (d+d)) (c:=c)
      (fun i I=>(Q i I i I).mpr (by rw [A.zero,B.zero]))) (fun _ U _ V _=>Q _ U _ V)
  rw [not_nonempty_iff_eq_empty.mp T]
  intro w k N _
  refine ⟨∅,empty_subset _,Clique.empty _,?_⟩
  intro S L _ V
  rw [subset_empty.mp L,sum_empty] at V
  exact False.elim (N.ne V)

theorem compare_iff (A:FourPoint X) (B:FourPoint Y):
    Layers (fun u v=>Y u v≤X u v) E w k ↔
      ∀S⊆E,(∀i∈S,∀j∈S,i≠j → Y i j≤X i j) → ∑i∈S,w i≤k :=
  (dominates A B E).iff

end Both

end Threshold

end Torus.Decomposition
