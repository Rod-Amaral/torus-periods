import TorusFiveSpinePair
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable (h:Second a z i j t)
include h

theorem Second.book (hx:x<3^(a+3)) (hd:2≤d) (le:d≤a+4) (ns:d=a+4 ∨ s≠0)
    (nr:r≠0) (apart:d=2→ r≠s) :
    2*3^(a+4) + freePart (a+1) z (put i (put j x)) (d+1,s) +
      (3^(a+4)-load (a+5) 3 r z (put i (put j x))) ≤
    3*(3*early (a+3) (shift a (child z i) j) x) := by
  obtain ⟨v,R⟩:=(h.ok.restrict i).slot h.active h.ne h.same
  have G:=(R x hx).branch h.ok
  have g:=seven (a:=a+1) h.ok (put_lt i (put_lt j hx)) G.1 G.2.1 hd le ns nr apart
  have L (r:T) (w:r≠0):=h.cash (d:=0) hx w (by omega)
  have M (r:T) (w:r≠0):=h.cash (d:=1) hx w (by omega)
  rw [L 1 (by decide),L 2 (by decide),M 1 (by decide),M 2 (by decide),
    show a+1+3=a+4 from rfl,show a+1+4=a+5 from rfl] at g
  unfold early
  omega

theorem Second.core : Core (a+5) (2*(a+5)+1) z a (a+1) (shift a (child z i) j) := by
  refine ⟨h.ok,le_rfl,?_,twin_live (a:=a+1) h.ok h.flat h.active h.ne h.same,?_,?_⟩
  · rw [show a+1+7+a=2*a+8 by omega]
    exact ((Below.start.branch i).branch j).lower h.ready
  · intro x hx y hy
    have g:=h.low x hx y hy
    rw [cut_diff (Lip.sub (h.ok.restrict i).lip j) h.ready hx hy,pow_succ'] at g
    exact (mul_dvd_mul_iff_left (by decide:((3:ℕ):ℤ)≠0)).mp g
  intro x hx d hd le s ns
  obtain ⟨r,nr,ne⟩:=(by decide:∀s:T,∃r:T,r≠0 ∧ r≠s) s
  have g:=h.book hx hd le ns nr (fun _=>ne)
  have f:=gapBound (a:=a+1) h.ok (put i (put j x)) (w:=(d+1,s))
    (allowed_iff.mpr ⟨by omega,ns.symm.imp_right (by omega)⟩)
  have L:=(Nat.mul_le_mul_left 3 (gap_shift (Lip.sub (h.ok.restrict i).lip j) h.ready hx d s)).trans
    (gap_branch (h.ok.restrict i).lip j (a+3) (d+1) x s)
  have B:=((Nat.mul_le_mul_left 3 L).trans (gap_branch h.ok.lip i (a+4) (d+1) (put j x) s)).trans f
  change 3*(3*gap (a+3) d s (shift a (child z i) j) x)≤
    freePart (a+1) z (put i (put j x)) (d+1,s) at B
  rw [pow_succ' 3 (a+3),pow_succ' 3 (a+2)] at g
  omega

theorem Second.impossible (ha:0<a) : False := by
  apply h.core.impossible
  intro x hx
  have g:=h.book (s:=1) (r:=2) hx (d:=2) le_rfl (by omega) (.inr (by decide)) (by decide)
    (fun _=>by decide)
  have L (r:T) (w:r≠0):=h.cash (d:=2) hx w (by omega)
  dsimp only [freePart] at g
  rw [show a+1+4=a+5 from rfl,show a+1+3=a+4 from rfl,L 1 (by decide),L 2 (by decide),
    pow_succ' 3 (a+3),pow_succ' 3 (a+2)] at g
  omega

#print axioms Second.impossible

end Torus.Pencil.Trio.Deeper
