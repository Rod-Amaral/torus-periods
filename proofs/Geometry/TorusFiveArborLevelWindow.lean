import TorusFiveArborLevelTail
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

/-- Combining the two ranges. -/
theorem halfWindow (odd:2<p) (N:s≠0) (room:D<B) (H:Feasible p (B+1) n z)
    (tight:n≤heightIndex p (B+1-D)+2*D)
    (win:B+1≤9 ∨ (p≠5 ∧ B+1≤11)):
    ∃x<p^(B+1),p^B≤2*load (B+1) D s z x:=by
  by_cases L:D≤5
  · exact halfFive odd N L room H tight
  apply halfTail odd N room H tight
  rcases win with X|⟨E,X⟩
  · exact .inl (by omega)
  exact .inr ⟨E,by omega⟩

theorem obstruction (odd:2<p) (N:s≠0) (room:D<B) (H:Feasible p (B+1) n z)
    (tight:n≤heightIndex p (B+1-D)+2*D) (L:Thin p B D s z):
    6≤D ∧ 2*(B+1)+3≤n ∧ (if p=5 then 4 else 6)≤B+1-D ∧
    ¬Orderly p (B+1) n z:=by
  have E:¬∃x<p^(B+1),p^B≤2*load (B+1) D s z x:=by
    rintro ⟨x,hx,t⟩
    exact t.not_gt (L x hx)
  refine ⟨?_,?_,?_,fun R=>E (orderedHalf odd N room H R tight)⟩
  · by_contra! h
    exact E (halfFive odd N (by omega) room H tight)
  · by_contra! h
    exact E (halfAllTwo odd N room H (by omega) tight)
  by_contra! h
  apply E (halfTail odd N room H tight ?_)
  split at h
  · exact Or.inl (by omega)
  next ne=>exact Or.inr ⟨ne,by omega⟩

#print axioms halfWindow
#print axioms obstruction

end Depth

end Torus.Pencil.Arbor
