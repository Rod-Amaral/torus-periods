import TorusFiveCodeBetween
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def bud (z:ℕ→ℤ) (i:T) := Torus.Tree.cut 3 1 (child z i)
variable (h:Sisters z i l)
include h

theorem Sisters.sum (j:T) :
    cross 1 1 1 z i j.val + cross 1 1 2 z i j.val≤3 := by
  rw [h.between (by decide),h.between (by decide),←sum_add_distrib]
  have s:∑_:T,(1:ℕ)=3:=by simp [ZMod.card]
  refine le_trans ?_ s.le
  apply sum_le_sum
  intro t _
  have g:(3:ℤ)^1∣z (put l t.val)-z (put i j.val):=by rw [pow_one];exact h.low j t
  simp only [hit_digit g]
  split <;> split <;> try decide
  next v w =>
    have:=mul_right_cancel₀ (sub_ne_zero.mpr h.ne) (v.symm.trans w)
    exact False.elim ((by decide:(1:T)≠2) this)

theorem Sisters.grows : ¬Quiet 3 1 (bud z i) := by
  intro q
  unfold bud at q
  obtain ⟨x,hx,d,hd,le,r,nr,g⟩:=late_one (h.valid.restrict i) h.quiet q
  obtain ⟨j,rfl⟩:∃j:T,x=j.val:=⟨↑x,(ZMod.val_natCast_of_lt hx).symm⟩
  have E:=h.left _ hx d hd le r (.inr nr)
  rw [load_step h.valid.lip,load_step h.valid.lip,shift_load (Lip.sub h.valid.lip i) h.quiet 0 1 hx,
    shift_load (Lip.sub h.valid.lip i) h.quiet 0 2 hx,q _ hx 1 (by decide),q _ hx 2 (by decide)] at E
  have L:=gap_branch h.valid.lip i 1 d j.val r
  have:=h.sum j
  norm_num at L
  omega

theorem Sisters.blank (nr:r≠0) (hx:x<3^1) : cross 1 1 r z i x=0:=by
  by_contra v
  apply h.grows
  apply quiet_level (h.valid.restrict i) h.quiet nr
  intro y hy
  have e:=h.quiet.deep (Lip.sub h.valid.lip i) hx hy (k:=0) (by simp)
  have f:=load_any (d:=1) h.valid.free (put_lt i hy) nr
  rw [load_step h.valid.lip,←identical_cross h.valid.lip e] at f
  norm_num at f ⊢
  omega

theorem Sisters.split : Active (root 3 (bud z i)) := by
  by_contra v
  exact h.grows (all_quiet ((h.valid.restrict i).cut h.quiet).lip v (fun _=>zero_quiet 3 _))

#print axioms Sisters.blank

end Torus.Pencil.Trio
