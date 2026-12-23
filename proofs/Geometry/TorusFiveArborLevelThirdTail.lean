import TorusFiveArborLevelAllThree
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem ternaryTail {r:ZMod 3} (N:r≠0) (room:D<B) (H:Feasible 3 (B+1) n z)
    (tight:n≤heightIndex 3 (B+1-D)+2*D) (tail:B+1-D≤7):
    ∃x<3^(B+1),3^B≤2*load (B+1) D r z x:=by
  by_cases k:B+1-D≤5
  · exact halfTail (by decide) N room H tight (.inr ⟨by decide,k⟩)
  have U:=smallTernary (by omega:6≤B+1-D) tail
  exact halfAllThree rfl N room H (by omega) tight

theorem ternaryNecessary {r:ZMod 3} (N:r≠0) (room:D<B) (H:Feasible 3 (B+1) n z)
    (tight:n≤heightIndex 3 (B+1-D)+2*D) (L:Thin 3 B D r z):
    6≤D ∧ 8≤B+1-D ∧ 14≤B+1 ∧ 2*(B+1)+4≤n:=by
  have none:¬∃x<3^(B+1),3^B≤2*load (B+1) D r z x:=by
    rintro ⟨x,hx,t⟩
    exact t.not_gt (L x hx)
  have e:6≤D:=(obstruction (by decide) N room H tight L).1
  have a:8≤B+1-D:=by
    by_contra! h
    exact none (ternaryTail N room H tight (by omega))
  refine ⟨e,a,by omega,?_⟩
  by_contra! h
  exact none (halfAllThree rfl N room H (by omega) tight)

#print axioms ternaryTail
#print axioms ternaryNecessary

end Depth

end Torus.Pencil.Arbor
