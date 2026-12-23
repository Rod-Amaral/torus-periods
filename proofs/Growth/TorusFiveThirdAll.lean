import TorusFiveThirdCore
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem three_all (h:Feasible 3 (a+7) (2*(a+7)+1) z) : Prefix 3 (a+7) 3 z:=by
  have B:=nine_all (a:=a+1) h
  have P:Board (a+7) (2*(a+7)+1) z (a+1) (a+3) z:=by
    refine ⟨h,le_rfl,?_,not_quiet (a:=a+5) (by decide) ⟨h.lip,h.free⟩,B,fun _ hx=>initial h hx⟩
    rw [show a+3+4+5+(a+1+2)=2*(a+7)+1 by omega]
    exact .start
  have b:=bill_start (a:=a+1) h
  obtain ⟨f,v⟩:=B.tint
  obtain ⟨c,i,m,full⟩:=critical_narrow (a:=a+1) (d:=0) h B v
  have w:Solid 3 (a+6) (f ∘ put i) c:=by
    by_contra e
    obtain ⟨j,k,t,_,d,_⟩:=P.find v m e
    exact P.impossible d (fun _ li=>P.across b v m full e li) b h
  have M (x:ℕ) (hx:x<3^(a+7)):f x=c:=by
    obtain ⟨l,u,hu,rfl⟩:=breakdown hx
    by_cases li:l=i
    · exact li.symm ▸ w u hu
    exact full l li u hu
  intro x hx y hy
  exact (v.diff hx hy).mp ((M x hx).trans (M y hy).symm)

theorem first_2187 (h:Feasible 3 7 15 z) :
    ∀ x<2187, ∀ y<2187, z x≡z y [ZMOD 27] := fun x hx y hy=>
  Int.modEq_iff_dvd.mpr (three_all (a:=0) h x hx y hy)

theorem fourth_trit (h:Feasible 3 (a+7) (2*(a+7)+1) z) :
    ∃ c:ℤ,26*3^(a+4) ≤ ((range (3^(a+7))).filter (fun x=>z x≡c [ZMOD 81])).card := by
  exact first_narrow (a:=a) (d:=1) h (three_all h)

#print axioms three_all
#print axioms first_2187
#print axioms fourth_trit

end Torus.Pencil.Trio.Deeper
