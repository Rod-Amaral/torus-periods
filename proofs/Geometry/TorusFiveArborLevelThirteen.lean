import TorusFiveArborLevelThird
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem smallTernary {u:ℕ} (a:6≤u) (b:u≤7):heightIndex 3 u≤2*u+3:=by
  have K:=shortBase (by decide:2<3) (by omega:1<u-2)
    (.inr ⟨by decide,by omega⟩)
  have L:=two_step (by omega:0<u-2) (by decide:2<3) (by decide)
  rw [show u-2+2=u by omega] at L
  omega

theorem ternaryThirteen {r:ZMod 3} (N:r≠0) (room:D<B) (H:Feasible 3 (B+1) n z)
    (tight:n≤heightIndex 3 (B+1-D)+2*D) (win:B+1≤13):
    ∃x<3^(B+1),3^B≤2*load (B+1) D r z x:=by
  by_cases small:D≤5
  · exact halfFive (by decide) N small room H tight
  by_cases tail:B+1-D≤5
  · exact halfTail (by decide) N room H tight (.inr ⟨by decide,tail⟩)
  have U:=smallTernary (by omega:6≤B+1-D) (by omega)
  exact halfThree rfl N (by omega) room H (by omega) tight

theorem ternaryBarrier {r:ZMod 3} (N:r≠0) (room:D<B) (H:Feasible 3 (B+1) n z)
    (tight:n≤heightIndex 3 (B+1-D)+2*D) (L:Thin 3 B D r z):
    14≤B+1 ∧ (2*(B+1)+4≤n ∨ B+1+5≤2*D):=by
  have F₁:¬∃x<3^(B+1),3^B≤2*load (B+1) D r z x:=by
    rintro ⟨x,hx,t⟩
    exact t.not_gt (L x hx)
  constructor
  · by_contra! h
    exact F₁ (ternaryThirteen N room H tight (by omega))
  by_contra! h
  exact F₁ (halfThree rfl N (by omega) room H (by omega) tight)

#print axioms ternaryThirteen
#print axioms ternaryBarrier

end Depth

end Torus.Pencil.Arbor
