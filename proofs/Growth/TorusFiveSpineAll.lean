import TorusFiveSpineTwo
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem no_second_trit (h:Feasible 3 (a+6) (2*(a+6)+1) z) (i:T) :
    ¬Active (root 3 (child z i)) := by
  intro act
  obtain ⟨j,t,tj,e⟩:=(h.restrict i).duplicate (by decide)
  exact Second.impossible (a:=a+1) (z:=z) (i:=i) (j:=j) (t:=t) ⟨h,act,tj,e⟩ (by omega)

theorem nine_all (h:Feasible 3 (a+6) (2*(a+6)+1) z) : Prefix 3 (a+6) 2 z := by
  have flat:=no_first (a:=a+2) h
  have b:¬Quiet 3 (a+6) z:=not_quiet (a:=a+4) (by decide) ⟨h.lip,h.free⟩
  have live:=Below.no_exit (by decide) h le_rfl .start b flat
  exact h.live_join flat live (fun i=>fixed_low (Lip.sub h.lip i) (no_second_trit h i) (a+4))

theorem first_729 (h:Feasible 3 6 13 z) :
    ∀ x<729, ∀ y<729, z x≡z y [ZMOD 9] := fun x hx y hy=>
  Int.modEq_iff_dvd.mpr (nine_all (a:=0) h x hx y hy)

#print axioms no_second_trit
#print axioms nine_all
#print axioms first_729

end Torus.Pencil.Trio.Deeper
