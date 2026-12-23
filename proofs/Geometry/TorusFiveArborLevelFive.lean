import TorusFiveArborLevelInduce
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem Frame.prefix (odd:2<p) (D5:D≤5) (E:Frame p A D s 0 (A+D) n z)
    (small:t≤D):Prefix p (A+D+1) t z:=by
  induction t with
  | zero=>intro x hx y hy;rw [pow_zero];exact one_dvd _
  | succ t ih=>
    have H:=ih (by omega)
    have J:A+D=(A+D-(t+1))+t+1:=by omega
    let a:=A+D-(t+1)
    have L:Frame p A D s 0 (a+t+1) n z:=by
      rw [show a+t+1=A+D from J.symm];exact E
    rw [J] at H ⊢
    exact L.extend odd D5 small H

theorem noDiscount (odd:2<p) (N:s≠0) (D5:D≤5) (pos:0<A):
    ¬Possible p A D s:=by
  induction D using Nat.strong_induction_on with
  | ind D ih=>
    rintro ⟨z,H,L⟩
    have E:Frame p A D s 0 (A+D) (heightIndex p (A+1)+2*D) z:=
      ⟨H,L,rfl,rfl,fun _ e=>ih _ e (by omega)⟩
    have P:=E.prefix odd D5 (le_refl D)
    have K:=index_steps p (a:=A+1) (by omega) D
    rw [show A+1+D=A+D+1 by omega] at K
    obtain ⟨x,hx,W⟩:=H.half (by omega:0<A+D) P (by omega) N
    exact (not_lt_of_ge W) (L x hx)

/-- Every nonzero direction at level d must reach at least half the capacity
    at some input if the height is at most h_(A-d)+2d and d is at most five. -/
theorem halfFive {B:ℕ} (odd:2<p) (N:s≠0) (D5:D≤5) (room:D<B)
    (H:Feasible p (B+1) n z) (tight:n≤heightIndex p (B+1-D)+2*D):
    ∃x<p^(B+1),p^B≤2*load (B+1) D s z x:=by
  by_contra! h
  apply noDiscount odd N D5 (show 0<B-D by omega)
  refine ⟨z,?_,?_⟩
  · rw [show B-D+D=B by omega,show B-D+1=B+1-D by omega]
    exact H.raise_height tight
  rw [show B-D+D=B by omega]
  exact h

#print axioms noDiscount
#print axioms halfFive

end Depth

end Torus.Pencil.Arbor
