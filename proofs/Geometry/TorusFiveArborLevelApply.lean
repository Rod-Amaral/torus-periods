import TorusFiveArborLevelFive
import TorusFiveArborSixthCommon
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

/-- Any improvement on the two-input-digit construction has to meet this test. -/
theorem twoLevels (odd:2<p) (N:s≠0) (H:Feasible p (a+4) n z)
    (gain:n<heightIndex p (a+2)+5):
    ∃x<p^(a+4),p^(a+3)≤2*load (a+4) 2 s z x:=by
  exact halfFive (B:=a+3) odd N (by decide:2≤5) (by omega) H
    (by rw [show a+3+1-2=a+2 by omega];omega)

theorem at729 (r:ZMod 3) (N:r≠0) (H:Feasible 3 6 14 z):
    ∃x<729,122≤load 6 2 r z x:=by
  obtain ⟨x,hx,L⟩:=twoLevels (a:=2) (by decide) N H
    (by rw [show 2+2=4 by decide,Fuse.Wing.tenth];decide)
  refine ⟨x,hx,?_⟩
  norm_num at L
  omega

theorem atFourth (odd:2<p) (N:s≠0) (H:Feasible p 4 9 z):
    ∃x<p^4,p^3≤2*load 4 2 s z x:=by
  apply twoLevels (a:=0) odd N H
  rw [zero_add]
  have B:=odd_index (by decide:1<2) odd
  omega

#print axioms twoLevels
#print axioms at729
#print axioms atFourth

end Depth

end Torus.Pencil.Arbor
