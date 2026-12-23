import TorusFiveArborLevelOrdered
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

/-- No bound on the direction level for a graph satisfying the hereditary
    condition on flat, nonquiet nodes. -/
theorem orderedHalf (odd:2<p) (N:s≠0) (room:D<B) (H:Feasible p (B+1) n z)
    (reg:Orderly p (B+1) n z) (tight:n≤heightIndex p (B+1-D)+2*D):
    ∃x<p^(B+1),p^B≤2*load (B+1) D s z x:=by
  by_contra! L
  have K:=(odd_index (show 1<B+1 by omega) odd).trans (H.index_le (by omega))
  obtain ⟨h,rfl⟩:=Nat.exists_eq_add_of_le' (show 2*D≤n by omega)
  apply orderedImpossible (D:=D) (h:=h) H reg odd N (show 0<B-D by omega)
  · rw [show B-D+1=B+1-D by omega];omega
  refine ⟨z,?_,?_⟩
  · rw [show B-D+D=B by omega]
    exact .start
  rw [show B-D+D=B by omega]
  exact L

/-- At the line-count lower bound all levels up to m-2 attain half the
    direction capacity somewhere, for each nonzero direction independently. -/
theorem halfAllTight (odd:2<p) (N:s≠0) (room:D<B) (H:Feasible p (B+1) n z)
    (tight:n≤2*(B+1)+1):
    ∃x<p^(B+1),p^B≤2*load (B+1) D s z x:=by
  apply orderedHalf odd N room H
  · intro a n z u live flat i
    exact u.no_exit odd H tight live flat i
  have :=odd_index (show 1<B+1-D by omega) odd
  omega

#print axioms orderedHalf
#print axioms halfAllTight

end Depth

end Torus.Pencil.Arbor
