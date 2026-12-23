import TorusFiveDepthBank
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def shift (a:ℕ) (z:ℕ→ℤ) (i:T) := Torus.Tree.cut 3 (a+3) (child z i)

structure First (a:ℕ) (z:ℕ→ℤ) (i l:T) : Prop where
  valid:Feasible 3 (a+4) (2*(a+4)+1) z
  active:Active (root 3 z)
  ne:l≠i
  eq:root 3 z l=root 3 z i

variable (h:First a z i l)
include h

theorem First.symm : First a z l i :=⟨h.valid,h.active,h.ne.symm,h.eq.symm⟩
theorem First.ready : Quiet 3 (a+3) (child z i) :=
  no_second h.valid.lip h.valid.free h.active i

theorem First.start : Prefix 3 (a+3) (a+2) (child z i) :=
  Below.ternary_branch (a:=a+1) h.valid le_rfl .start h.active h.ne h.eq

theorem First.short : Prefix 3 (a+3) (a+1) (shift a z i) := by
  intro x hx y hy
  have g:=h.start x hx y hy
  rw [cut_diff (Lip.sub h.valid.lip i) h.ready hx hy,pow_succ'] at g
  exact (mul_dvd_mul_iff_left (by decide:((3:ℕ):ℤ)≠0)).mp g

theorem First.cash (hx:x<3^(a+3)) (nr:r≠0) (B:Prefix 3 (a+3) (d+1) (child z i))
    (C:Prefix 3 (a+3) (d+1) (child z l)) :
    load (a+4) (d+1) r z (put i x)=3*load (a+3) d r (shift a z i) x := by
  rw [load_step h.valid.lip,clear_cross h.valid h.active h.ne h.eq B C (Nat.succ_pos d) hx nr,
    shift_load (Lip.sub h.valid.lip i) h.ready d r hx,zero_add]
  rfl

theorem First.book (hx:x<3^(a+3)) (hd:2≤d) (le:d≤a+3) (ns:d=a+3 ∨ s≠0)
    (nt:t≠0) (apart:d=2→t≠s) :
    2*3^(a+3) + freePart a z (put i x) (d+1,s) + (3^(a+3)-load (a+4) 3 t z (put i x)) ≤
    3*early (a+3) (shift a z i) x := by
  obtain ⟨r,R⟩:=h.valid.slot h.active h.ne h.eq
  have G:=R x hx
  have g:=seven (a:=a) h.valid (put_lt i hx) G.1 G.2.1 hd le ns nt apart
  have L (r:T) (w:r≠0):=h.cash (d:=0) hx w (h.start.lower (by omega))
    (h.symm.start.lower (by omega))
  have M (r:T) (w:r≠0):=h.cash (d:=1) hx w (h.start.lower (by omega))
    (h.symm.start.lower (by omega))
  rw [L 1 (by decide),L 2 (by decide),M 1 (by decide),M 2 (by decide)] at g
  unfold early
  omega

#print axioms First.book

end Torus.Pencil.Trio.Deeper
