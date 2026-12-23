import TorusFiveArborBothColor
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}

namespace Both
variable {f g:ι→ℕ}


variable {D:ι→ι→ℤ} {C:Fin k→Finset ι} {i j:Fin k}


theorem OrderRule.perfect (A:OrderRule R c D) (G:∀i∈E,R i i) : Perfect R E :=by
  intro w k N H
  have K:OrderRule (cloned R) (c ∘ Prod.fst) (fun u v=>D u.1 v.1):=by
    exact ⟨fun Q=>A.swap Q,fun U V W=>A.path U V W,fun U V W=>A.nest U V W⟩
  exact extend G N (colorRule K (fun _ L D=>sizes H L D))

theorem perfect (A:Tree X) (B:Tree Y) (J:Joint c f g)
    (G:∀i∈E,Edge X Y f g i i) : Perfect (Edge X Y f g) E :=
  (rule A B J).perfect G

theorem sum_perfect (A:Tree X) (B:Tree Y) (G:∀i∈E,X i i+c i+c i ≤ Y i i) :
    Perfect (fun u v=> X u v+c u+c v ≤ Y u v) E :=by
  have Z:Edge X Y c c = (fun u v=>X u v+c u+c v ≤ Y u v):=by
    funext u v
    unfold Edge
    apply propext
    omega
  rw [←Z]
  exact perfect A B (c:=c) (fun _ _ H=>⟨H,H⟩) (by rwa [Z])

theorem scaled (A:Tree X) (d:ℕ) : Tree (fun u v=>X u v+d) :=
  ⟨fun u v=>congrArg (·+d) (A.swap u v),fun u v w=>by
    have :=A.through u v w
    omega⟩

end Both

end Threshold

end Torus.Decomposition
