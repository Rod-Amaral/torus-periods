import TorusFiveArborLevelFrontBlock
namespace Torus.Pencil.Trio.Gain.Front
open Finset Torus.Tree Torus.Square Torus.Pencil.Arbor.Depth
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

theorem frontBound (H:Feasible 3 (a+3) (a+3+(b+1)) z) (live:¬Quiet 3 (a+3) z)
    (bound:∀x<3^(a+3),9*waste 3 (a+3) b z x≤17*3^(a+2))
    (early:∀x<3^(a+3),18*start (a+3) z x≤25*3^(a+2)):False:=by
  induction a generalizing z with
  | zero=>
    rw [show 0+3+(b+1)=b+4 by omega] at H
    refine noLow ⟨H,live,fun x hx=>?_,fun x hx=>?_⟩
    · have h:=bound x hx;norm_num at h;omega
    have h:=early x hx;norm_num at h;omega
  | succ a ih=>
    rw [show a.succ+3+(b+1)=a+3+(b+1)+1 by omega] at H
    have no (R:Shortfall 3 (a+3) b (3+3) z):False:=by
      obtain ⟨x,hx,L⟩:=R
      have:=bound _ hx
      rw [show a.succ+3=a+3+1 by omega,show a.succ+2=a+3 by omega] at this
      have:=Nat.pow_pos (by decide:0<3) (n:=a+3)
      omega
    by_cases act:Active (root 3 z)
    · obtain ⟨i,l,li,e⟩:=H.duplicate (by decide)
      exact no (Shortfall.active H act li e ((H.restrict i).short1 (by decide)))
    by_cases Q:Quiet 3 (a+3) (child z (0:T))
    · exact no (Shortfall.exit H live act Q ((H.restrict 0).short1 (by decide)))
    apply ih (H.restrict 0) Q
    · intro x hx
      have P:=bound _ (put_lt (0:T) hx)
      have V:=waste_branch H.lip 0 (a+3) b x
      rw [show a.succ+3=a+3+1 by omega,show 3^(a.succ+2)=3*3^(a+2) from pow_succ' 3 (a+2)] at P
      omega
    intro x hx
    have P:=early _ (put_lt (0:T) hx)
    have V:=startChild H.lip 0 (a+3) x
    rw [show a.succ+3=a+3+1 by omega,show 3^(a.succ+2)=3*3^(a+2) from pow_succ' 3 (a+2)] at P
    omega

#print axioms frontBound

end Torus.Pencil.Trio.Gain.Front
