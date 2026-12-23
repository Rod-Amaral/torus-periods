import TorusFiveArborLevelImproved
import TorusFiveArborNineTimes
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {R:ZMod 3}

theorem round729 (H:Feasible 3 6 14 z) (N:R≠0):
    ∃x<729,135≤load 6 2 R z x ∧ 27∣load 6 2 R z x:=by
  have E:14≤heightIndex 3 (5+1-2)+2*2:=by
    have T:=Torus.Pencil.Fuse.Arbor.ternaryLower (A:=5+1-2) (by decide)
    omega
  obtain ⟨x,hx,L⟩:=roundedDirections (B:=5) (D:=2) (by decide) N (by decide) H E
  refine ⟨x,hx,?_,load_divisor H.lip R 5 2 x⟩
  norm_num at L
  omega

theorem stronger729 (H:Feasible 3 6 14 z) (N:R≠0) (v:¬Prefix 3 6 1 z):
    ∃x<729,162≤load 6 2 R z x:=by
  have E:14≤heightIndex 3 (4+1-1)+2*(1+0+1):=by
    have T:=Torus.Pencil.Fuse.Arbor.ternaryLower (A:=4+1-1) (by decide)
    omega
  have P:Prefix 3 6 0 z:=fun _ _ _ _=>by rw [pow_zero];exact one_dvd _
  obtain ⟨x,hx,L⟩:=improved (a:=4) (t:=0) (d:=1) (by decide) N (by decide) H P v E
  refine ⟨x,hx,?_⟩
  norm_num at L
  omega

theorem max729 (H:Feasible 3 6 14 z) (N:R≠0) (P:Prefix 3 6 1 z) (v:¬Prefix 3 6 2 z):
    ∃x<729,load 6 2 R z x=243:=by
  have E:14≤heightIndex 3 (3+1-0)+2*(0+1+1):=by
    have T:=Torus.Pencil.Fuse.Arbor.ternaryLower (A:=3+1-0) (by decide)
    omega
  obtain ⟨x,hx,L⟩:=improved (a:=3) (t:=1) (d:=0) (by decide) N (by decide) H P v E
  refine ⟨x,hx,le_antisymm (load_any (a:=5) H.free hx N) ?_⟩
  norm_num at L
  omega

#print axioms round729
#print axioms stronger729
#print axioms max729

end Depth

end Torus.Pencil.Arbor
