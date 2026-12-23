import TorusFiveTrioFull
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem nine_live (h:Feasible 3 2 (b+3) z) (live:¬Quiet 3 2 z) :
    Shortfall 3 1 b 5 z := by
  have t:=h.index_le (by decide)
  rw [two_cost] at t
  have F (i:T):Feasible 3 (0+1) (0+1+(b+1)) (child z i):=by
    rw [show 0+1+(b+1)=b+2 by omega];exact h.restrict i
  by_cases act:Active (root 3 z)
  · obtain ⟨i,l,li,e⟩:=h.duplicate (by decide)
    exact (Shortfall.active (a:=0) h act li e ((F i).short1 (a:=0) (b:=b)
      (by decide))).weak (by decide)
  by_cases v:∃i:T,Quiet 3 1 (child z i)
  · obtain ⟨i,q⟩:=v
    exact (Shortfall.exit (a:=0) h live act q ((F i).short1 (a:=0) (b:=b)
      (by decide))).weak (by decide)
  apply deep_profile (by omega) h act
  exact fun i=>Classical.byContradiction (fun g=>
    v ⟨i,all_quiet (Lip.sub h.lip i) g (fun _=>zero_quiet 3 _)⟩)


theorem high_nine (h:Feasible 3 2 (2+(b+1)) z) : Shortfall 3 1 b 5 z := by
  induction b generalizing z with
  | zero=>have:=h.level_one (by decide);omega
  | succ b ih=>
    by_cases q:Quiet 3 2 z
    · exact Shortfall.restore h.lip q (ih (h.cut q))
    rw [show 2+(b+1+1)=b+1+3 by omega] at h
    exact nine_live h q

theorem ternary_short (h:Feasible 3 (a+2) (a+2+(b+1)) z) :
    Shortfall 3 (a+1) b 5 z := by
  induction a generalizing z with
  | zero=>exact high_nine h
  | succ a ih=>
    rw [show a.succ+2+(b+1)=a+2+(b+1)+1 by omega] at h
    exact (ih (h.restrict (0:T))).down h.lip

#print axioms ternary_short

end Torus.Pencil.Trio
