import TorusFiveCodeClear
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def rebased (z:ℕ→ℤ) (i:T) := Torus.Tree.cut 3 3 (child z i)

structure Twice (z:ℕ→ℤ) (i l:T) : Prop where
  valid:Feasible 3 4 9 z
  live:Active (root 3 z)
  ne:l≠i
  eq:root 3 z l=root 3 z i

variable (h:Twice z i l)
include h

theorem Twice.symm : Twice z l i :=⟨h.valid,h.live,h.ne.symm,h.eq.symm⟩
theorem Twice.ready : Quiet 3 3 (child z i) :=
  no_second h.valid.lip h.valid.free h.live i

theorem Twice.start : Prefix 3 3 2 (child z i) :=
  Below.ternary_branch (a:=1) h.valid le_rfl .start h.live h.ne h.eq

theorem Twice.base : Feasible 3 3 7 (rebased z i) := (h.valid.restrict i).cut h.ready

theorem Twice.charge (hx:x<3^3) (nr:r≠0) (B:Prefix 3 3 (d+1) (child z i))
    (C:Prefix 3 3 (d+1) (child z l)) :
    load 4 (d+1) r z (put i x)=3*load 3 d r (rebased z i) x := by
  rw [load_step h.valid.lip,clear_cross h.valid h.live h.ne h.eq B C (Nat.succ_pos d) hx nr,
    shift_load (Lip.sub h.valid.lip i) h.ready d r hx,zero_add]
  rfl

theorem Twice.cap (hx:x<3^3) (hd:2≤d) (le:d≤3) (nr:d=3 ∨ r≠0)
    (ns:s≠0) (diff:d=2→s≠r) :
    54 + 3*gap 3 d r (rebased z i) x + (27-load 4 3 s z (put i x)) ≤
      3*early 3 (rebased z i) x := by
  obtain ⟨t,a⟩:=h.valid.slot h.live h.ne h.eq
  have E:=a x hx
  have g:=seven_charges h.valid (put_lt i hx) E.1 E.2.1 hd le nr ns diff
  have L (r:T) (w:r≠0):=h.charge hx w (h.start.lower (by decide:0+1≤2))
    (h.symm.start.lower (by decide:0+1≤2))
  have M (r:T) (w:r≠0):=h.charge (d:=1) hx w h.start h.symm.start
  norm_num at L M
  rw [L 1 (by decide),L 2 (by decide),M 1 (by decide),M 2 (by decide)] at g
  have R:=((Nat.mul_le_mul_left 3 (gap_shift (Lip.sub h.valid.lip i) h.ready hx d r)).trans
    (gap_branch h.valid.lip i 3 (d+1) x r))
  change 3*gap 3 d r (rebased z i) x ≤ gap 4 (d+1) r z (put i x) at R
  unfold early
  omega

theorem Twice.fund : funded (rebased z i) := by
  intro x hx d hd le r nr
  obtain ⟨s,ns,n⟩:=otherSlope r
  have:=h.cap hx hd le nr ns (fun _=>n)
  omega
where
  otherSlope : ∀r:T,∃s:T,s≠0 ∧ s≠r:=by decide

theorem Twice.full (B:Prefix 3 3 3 (child z i)) (C:Prefix 3 3 3 (child z l)) :
    balanced (rebased z i) := by
  intro x hx d hd le r nr s ns diff
  have g:=h.cap hx hd le nr ns diff
  rw [h.charge (d:=2) hx ns B C] at g
  omega

#print axioms Twice.fund
#print axioms Twice.full

end Torus.Pencil.Trio
