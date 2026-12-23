import TorusFiveDepthFirst
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable (h:First a z i l)
include h

theorem First.core : Core (a+4) (2*(a+4)+1) z a a (shift a z i) := by
  refine ⟨h.valid,le_rfl,?_,?_,h.short,?_⟩
  · rw [show a+7+a=2*a+7 by omega]
    exact (Below.start.branch i).lower h.ready
  · have g:Feasible 3 (a+3) (2*(a+3)+1) (shift a z i):=(h.valid.restrict i).cut h.ready
    exact not_quiet (a:=a+1) (by decide) ⟨g.lip,g.free⟩
  intro x hx d hd le s ns
  obtain ⟨t,nt,ne⟩:=(by decide:∀s:T,∃t:T,t≠0 ∧ t≠s) s
  have g:=h.book hx hd le ns nt (fun _=>ne)
  have f:=gapBound (a:=a) h.valid (put i x) (w:=(d+1,s))
    (allowed_iff.mpr ⟨by omega,ns.symm.imp_right (by omega)⟩)
  have b:=((Nat.mul_le_mul_left 3 (gap_shift (Lip.sub h.valid.lip i) h.ready hx d s)).trans
    (gap_branch h.valid.lip i (a+3) (d+1) x s)).trans f
  change 3*gap (a+3) d s (shift a z i) x≤freePart a z (put i x) (d+1,s) at b
  rw [pow_succ' 3 (a+2)] at g
  omega

theorem First.more : Prefix 3 (a+3) (a+3) (child z i) := by
  intro x hx y hy
  rw [cut_diff (Lip.sub h.valid.lip i) h.ready hx hy,pow_succ']
  exact mul_dvd_mul_left _ (h.core.long _ hx _ hy)

theorem First.impossible : False := by
  apply h.core.impossible
  intro x hx
  have g:=h.book (s:=1) (t:=2) hx (d:=2) le_rfl (by omega) (.inr (by decide)) (by decide)
    (fun _=>by decide)
  have L (r:T) (w:r≠0):=h.cash (d:=2) hx w (h.more.lower (by omega))
    (h.symm.more.lower (by omega))
  dsimp only [freePart] at g
  rw [L 1 (by decide),L 2 (by decide),pow_succ' 3 (a+2)] at g
  omega

omit h in
theorem no_first (h:Feasible 3 (a+4) (2*(a+4)+1) z) : ¬Active (root 3 z) := by
  intro act
  obtain ⟨i,l,li,e⟩:=h.duplicate (by decide)
  exact First.impossible (a:=a) (z:=z) (i:=i) (l:=l) ⟨h,act,li,e⟩

omit h in
theorem two_trits (h:Feasible 3 (a+4) (2*(a+4)+1) z) :
    ∃i j:T,∃v:ℤ,∀l t:T,(l,t)≠(i,j)→∀x:ℕ,z (put l (put t x))≡v [ZMOD 9] :=
  wide_residues h (no_first h)

#print axioms no_first
#print axioms two_trits

end Torus.Pencil.Trio.Deeper
