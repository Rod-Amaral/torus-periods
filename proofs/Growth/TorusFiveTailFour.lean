import TorusFiveTailBranches
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem advance (h:Feasible 3 (a+d+8) (2*(a+d+8)+1) z)
    (B:Prefix 3 (a+d+8) (d+3) z) : Prefix 3 (a+d+8) (d+4) z:=by
  obtain ⟨f,v⟩:=B.tint
  have P:Board (a+d+8) (2*(a+d+8)+1) z (a+d+2) (a+d+4) z:=by
    refine ⟨h,le_rfl,?_,not_quiet (a:=a+d+6) (by decide) ⟨h.lip,h.free⟩,B.lower (by omega),
      fun _ hx=>initial h hx⟩
    rw [show a+d+4+4+5+(a+d+2+2)=2*(a+d+8)+1 by omega]
    exact .start
  have g:∃c:ZMod 3,narrowTree (a+4) (d+1) f c:=by
    rw [show a+d+8=a+1+(d+1)+6 by omega] at h B v
    exact critical_narrow (a:=a+1) (d:=d+1) h B v
  obtain ⟨c,m⟩:=g
  have E:=P.entire (a:=a) (d:=d) (bill_start (a:=a+d+2) h) B v m (cover_start (a:=a+d+1) h)
  intro x hx y hy
  exact (v.diff hx hy).mp ((E x hx).trans (E y hy).symm)

theorem tail_fixed (h:Feasible 3 (a+d+7) (2*(a+d+7)+1) z) : Prefix 3 (a+d+7) (d+3) z:=by
  induction d generalizing a with
  | zero=>exact three_all h
  | succ d ih=>
    apply advance (a:=a) (d:=d) h
    rw [show a+d+8=a+1+d+7 by omega]
    rw [show a+d.succ+7=a+1+d+7 by omega] at h
    exact ih (a:=a+1) h

variable {A:ℕ}

theorem last_four (h:Feasible 3 A (2*A+1) z) : Prefix 3 A (A-4) z:=by
  by_cases e:7≤A
  · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le e
    rw [show 7+d=0+d+7 by omega] at h ⊢
    rw [show 0+d+7-4=d+3 by omega]
    exact tail_fixed (a:=0) (d:=d) h
  by_cases u:6≤A
  · have:A=6:=by omega
    subst A
    exact nine_all (a:=0) h
  by_cases t:5≤A
  · have:A=5:=by omega
    subst A
    exact fixed_low h.lip (no_first (a:=1) h) 4
  rw [show A-4=0 by omega]
  intro x hx y hy
  simp

theorem all_widths_ternary (h:Feasible 3 A (2*A+1) z) :
    ∀ x<3^A,∀y<3^A, z x≡z y [ZMOD (3:ℤ)^(A-4)] :=
  fun x hx y hy=> Int.modEq_iff_dvd.mpr (last_four h x hx y hy)

#print axioms advance
#print axioms last_four
#print axioms all_widths_ternary

end Torus.Pencil.Trio.Deeper
