import TorusFiveArborOrderAll
import TorusFiveArborOrderMiss
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

open Peaks
variable {m:ℕ}
theorem Peak.locate (P:Peak p M J d z) (N:s≠0):
    ∃x<p^M,p^(M-1)≤2*slice M d J s z x:=by
  obtain ⟨le,u,hu,_,W⟩:=P
  obtain ⟨x,hx,L⟩:=W s N
  refine ⟨_,?_,L⟩
  have B:p^M=p^J*p^(M-J):=by rw [←pow_add,Nat.add_sub_of_le le.le]
  rw [B,add_comm]
  exact lt_of_lt_of_le (Nat.add_lt_add_left hu _) (by
    rw [←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hx)

theorem weaker (W:Weak p a d z):Miss p a d z:=by
  rintro J P
  obtain ⟨s,N,V⟩:=W
  obtain ⟨x,hx,B⟩:=P.locate N
  rw [Nat.add_sub_cancel] at B
  exact (V _ hx).not_ge (B.trans (Nat.mul_le_mul_left _ slice_le))

theorem Miss.later (R:Reduction p a n D k z m w) (A:Miss p a (D+d) z):
    Miss p (a-k) d w:=by
  intro J P
  obtain ⟨u,hu,vals⟩:=R.data
  have I:Within p (a-k) D k z w u:=⟨hu,vals⟩
  have E:=P.up I
  rw [show k+(a-k+1)=a+1 by have:=R.room;omega] at E
  exact A _ E

theorem Miss.strip (safe:2<p ∨ D+1+a≤n) (H:Feasible p (a+1) n z)
    (M:Miss p a D z) (room:D≤a):∃m w,Reduction p a n (D+1) D z m w:=by
  induction D using Nat.strong_induction_on generalizing z a n with
  | ind D ih=>
    by_cases C:Prefix p (a+1) D z
    · exact Peaks.reduce (by omega) H ((M.silent H C).pocket H.lip room)
    obtain ⟨t,W,P,B⟩:=prior C
    have U:Pocket p (t+1) (t+1) a z:=by
      obtain ⟨l,E⟩:=Nat.exists_eq_add_of_le' (show t+1≤a by omega)
      rw [E,←add_assoc] at H P B ⊢
      exact firstPocket H P B
    obtain ⟨h,w,R⟩:=Peaks.reduce (by omega) H U
    let j:=D-(t+1)
    have E:D=t+1+j:=by unfold j;omega
    have K:Miss p (a-(t+1)) j w:=Miss.later R (d:=j) (by rwa [←E])
    obtain ⟨l,v,T⟩:=ih j (by omega) (by have:=R.cost;omega) R.graph K (by omega)
    rw [E,add_assoc]
    exact ⟨_,_,R.link T⟩

#print axioms Miss.strip

end Orders

end Depth

end Torus.Pencil.Arbor
