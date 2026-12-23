import TorusFiveArborLevelRound
import TorusFiveArborLevelClear
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem Silent.rounded (S:Silent p a D z) (odd:2<p) (N:s≠0) (room:d<a)
    (H:Feasible p (a+1) n z) (tight:n≤heightIndex p (a+1-d)+2*d+D):
    ∃x<p^(a+1),p^a+p^(a-d)≤2*load (a+1) (d+D) s z x:=by
  induction D generalizing z n with
  | zero=>exact roundedDirections odd N room H tight
  | succ D ih=>
    have Q:Quiet p (a+1) z:=fun x hx r R=>S x hx 0 (Nat.succ_pos _) r (mem_units.mp R)
    have:=H.high_odd odd
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have T:Silent p a D (Torus.Tree.cut p (a+1) z):=by
      intro x hx d hd r R
      rw [←shift_load H.lip Q d r hx]
      exact S x hx _ (by omega) r R
    obtain ⟨x,hx,L⟩:=ih T (H.cut Q) (by omega)
    refine ⟨x,hx,?_⟩
    rwa [←Nat.add_assoc d D 1,shift_load H.lip Q _ _ hx]

theorem Pocket.rounded (S:Pocket p D k a z) (odd:2<p) (N:s≠0) (room:d+k<a)
    (H:Feasible p (a+1) n z) (tight:n≤heightIndex p (a-k+1-d)+2*d+D+k):
    ∃x<p^(a+1),p^a+p^(a-d)≤2*load (a+1) (d+D) s z x:=by
  induction S generalizing n with
  | @found a z Q=>exact Q.rounded odd N room H tight
  | @step k a z i S ih=>
    have:=H.high_odd odd
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    rw [Nat.succ_sub_succ_eq_sub] at tight
    obtain ⟨x,hx,L⟩:=ih (by omega) (H.restrict i) (by omega)
    refine ⟨put i x,put_lt i hx,?_⟩
    rw [load_step H.lip,show a+1-d=a-d+1 by omega,pow_succ',pow_succ' _ (a-d),
      ←mul_add]
    apply (Nat.mul_le_mul_left p L).trans
    rw [mul_left_comm p]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem improved (odd:2<p) (N:s≠0) (room:d<a) (H:Feasible p (a+t+2) n z)
    (P:Prefix p (a+t+2) t z) (v:¬Prefix p (a+t+2) (t+1) z)
    (tight:n≤heightIndex p (a+1-d)+2*(d+t+1)):
    ∃x<p^(a+t+2),p^(a+t+1)+p^(a+t+1-d)≤2*load (a+t+2) (d+t+1) s z x:=by
  rw [Nat.add_assoc d t 1]
  apply (firstPocket H P v).rounded odd N (by omega) H
  rw [show a+t+1-(t+1)=a by omega]
  omega

#print axioms improved

end Depth

end Torus.Pencil.Arbor
