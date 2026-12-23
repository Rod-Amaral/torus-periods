import TorusFiveArborOrderClear
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

open Peaks
theorem sectionGraph (H:Feasible p (J+(a+1)) (h+J) z) (U:u<p^J):
    ∃w,Feasible p (a+1) h w ∧ Within p a 0 J z w u:=by
  induction J generalizing z u with
  | zero=>exact ⟨z,by simpa using H,U,by simp [show u=0 by simpa using U]⟩
  | succ J ih=>
    obtain ⟨i,u,hU,rfl⟩:=breakdown U
    rw [Nat.succ_add] at H
    obtain ⟨w,W,E⟩:=ih (H.restrict i) hU
    refine ⟨w,W,put_lt i hU,?_⟩
    intro x hx y hy
    have X (v:ℕ):put i u+p^(J+1)*v=put i (u+p^J*v):=by
      unfold put;rw [pow_succ'];ring
    rw [X,X,dy H.lip,E.2 _ hx _ hy,Nat.add_succ,pow_succ',mul_assoc]

theorem localStart (I:Within p a 0 J z w u) (H:Feasible p (a+1) n w)
    (P:Prefix p (a+1) d w) (B:¬Prefix p (a+1) (d+1) w):
    Node p (J+(a+1)) J d z u:=by
  refine ⟨by omega,I.1,?_⟩
  rw [Nat.add_sub_cancel_left]
  constructor
  · intro x hx y hy
    rw [I.2 x hx y hy,zero_add,pow_add]
    exact mul_dvd_mul_left _ (P x hx y hy)
  intro s N
  obtain ⟨x,hx,L⟩:=(start H P B).locate N
  refine ⟨x,hx,?_⟩
  rw [Nat.add_sub_cancel] at L
  rw [show J+(a+1)-1=J+a by omega,pow_add]
  apply le_trans (Nat.mul_le_mul_left (p^J) L)
  rw [mul_left_comm]
  apply Nat.mul_le_mul_left
  simpa only [add_zero,zero_add] using slice_scale (J:=0) I s d hx

theorem nodeExists (odd:2<p) (H:Feasible p (a+1) n z) (J₁:J≤a) (U:u<p^J):
    ∃d,d+(a+1)<n ∧ Node p (a+1) J d z u:=by
  have K:=H.high_odd odd
  obtain ⟨h,rfl⟩:=Nat.exists_eq_add_of_le' (show J≤n by omega)
  obtain ⟨w,W,I⟩:=sectionGraph (a:=a-J) (by rwa [show J+(a-J+1)=a+1 by omega]) U
  obtain ⟨d,N,P,B⟩:=earliest odd W
  have R:=localStart I W P B
  rw [show J+(a-J+1)=a+1 by omega] at R
  exact ⟨d,by omega,R⟩

#print axioms nodeExists

end Orders

end Depth

end Torus.Pencil.Arbor
