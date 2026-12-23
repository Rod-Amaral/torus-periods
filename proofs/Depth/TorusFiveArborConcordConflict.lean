import TorusFiveArborConcordPressure
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p

theorem Paint.conflict (v:Paint p (a+1) (t+1) z i l f g) (H:Feasible p (a+2) n z)
    (li:l≠i) (C:Council p a t 1 (child z i) f) :False:=by
  obtain ⟨U,L⟩:=C.vote.any
  have K (B:F) (W:Needs p a t 1 (child z i) f B):Solid p (a+1) g B:=by
    intro y hy
    by_contra Y
    have E:=v.space H li Y (show Present p (a+1) g (g y) from ⟨y,hy,rfl⟩)
    exact W.2 (by intro j hj;rw [show j=0 by omega];exact E)
  have E:=K U L
  have S:Solo (Needs p a t 1 (child z i) f) U:=by
    intro A M
    have X:=Nat.pow_pos (prime p).pos (n:=a+1)
    exact ((K A M) 0 X).symm.trans (E 0 X)
  obtain ⟨V,Z,Q⟩:=C.vote.only U S
  obtain ⟨r,R,Y⟩:=v.empty H li Z.symm E
  exact C.guard U S V Q (t+1) (by omega) (by omega) r R Y

theorem no_pocket (odd:2<p) (H:Feasible p (a+1) n z) (le:k≤a)
    (tight:n<heightIndex p (a-k+1)+(D+k)) : Barren p D k a n z:=by
  refine ⟨H,le,?_⟩
  intro P
  obtain ⟨u,_,l,w,E,G,_⟩:=P.flatten odd H
  have Y:= (feasible_iff (show 0<a-k+1 by omega) (G.high_odd odd).le).mp ⟨w,G⟩
  omega

theorem Paint.fixed (v:Paint p (a+1) (t+1) z i l f g) (H:Feasible p (a+2) (n+1) z)
    (li:l≠i) (B:Barren p (t+2) k a n (child z i)) (small:k≤t+1)
    (det:DecidedBy p (a+1) k (t+1) (child z i)) :Solid p (a+1) f (f 0):=by
  intro x hx
  by_contra X
  have M:Moves p (a+1) f:=⟨x,hx,0,Nat.pow_pos (prime p).pos,X⟩
  have L:=v.tint H.lip
  cases k with
  | zero=>
    exact X ((L.diff hx (Nat.pow_pos (prime p).pos)).mpr
      (det _ hx _ (Nat.pow_pos (prime p).pos) (by simp)))
  | succ k=>
    apply v.conflict H li
    have E:=B.room
    obtain ⟨u,D⟩:=Nat.exists_eq_add_of_le E
    rw [show a=u+k+1 by omega] at B det M L ⊢
    exact B.council (b:=1) rfl L M (by omega) det
end Torus.Pencil.Arbor.Depth
