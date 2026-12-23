import TorusFiveSpineLong
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


structure Second (a:ℕ) (z:ℕ→ℤ) (i j t:T) : Prop where
  ok:Feasible 3 (a+5) (2*(a+5)+1) z
  active:Active (root 3 (child z i))
  ne:t≠j
  same:color z i t=color z i j

variable (h:Second a z i j t)
include h

theorem Second.flat : ¬Active (root 3 z):=no_first h.ok

theorem Second.fixed (l:T) (li:l≠i) (hx:x<3^(a+4)) :
    z (put l x) ≡ z (put i (put j 0)) [ZMOD (3:ℤ)^(a+3)] := by
  have B:=ordinary h.ok h.active li
  exact (B.mod_put h.ok.lip hx (Nat.pow_pos (prime 3).pos)).trans
    (twin_vote (a:=a+1) h.ok h.flat h.active h.ne h.same li B (by omega))

theorem Second.outside (hx:x<3^(a+3)) (hd:d≤a+2) (nr:r≠0) :
    cross (a+4) d r z i (put j x)=0:=by
  apply sum_eq_zero
  intro l _
  apply sum_eq_zero
  intro y hy
  apply ite_eq_right
  rintro ⟨li,m⟩
  have b:=twin_share (a:=a+1) h.ok h.flat h.active h.ne h.same j (.inl rfl) hx
  have g:=h.fixed l li (mem_range.mp hy)
  exact (match_fixed nr li m).2 (Int.modEq_iff_dvd.mp
    ((b.of_dvd (pow_dvd_pow _ (by omega))).trans (g.symm.of_dvd (pow_dvd_pow _ (by omega)))))

theorem Second.ready : Quiet 3 (a+3) (child (child z i) j) :=
  no_second (h.ok.restrict i).lip (h.ok.restrict i).free h.active j

theorem Second.low : Prefix 3 (a+3) (a+2) (child (child z i) j) :=
  Below.ternary_branch h.ok le_rfl (Below.start.branch i) h.active h.ne h.same

theorem Second.inside (hx:x<3^(a+3)) (hd:0<d) (le:d≤a+2) (nr:r≠0) :
    cross (a+3) d r (child z i) j x=0:=by
  have u:=h.ok.restrict i
  rw [only_pair u.lip h.active h.ne h.same hd]
  apply sum_eq_zero
  intro y hy
  apply ite_eq_right
  intro m
  have p:=Below.ternary_branch h.ok le_rfl (Below.start.branch i) h.active h.ne.symm h.same.symm
  have f:=twin_close (a:=a+1) h.ok h.flat h.active h.ne h.same le
  have pos:=Nat.pow_pos (by decide:0<3) (n:=a+3)
  exact (match_fixed nr h.ne m).2 (Int.modEq_iff_dvd.mp
    (((h.low.lower le).mod_put u.lip hx pos).trans
      (f.trans ((p.lower le).mod_put u.lip pos (mem_range.mp hy)))))

theorem Second.cash (hx:x<3^(a+3)) (nr:r≠0) (le:d+1≤a+2) :
    load (a+5) (d+1) r z (put i (put j x))=3*(3*load (a+3) d r (shift a (child z i) j) x) := by
  rw [load_step h.ok.lip,h.outside hx le nr,zero_add,load_step (h.ok.restrict i).lip,
    h.inside hx (Nat.succ_pos d) le nr,zero_add,
    shift_load (Lip.sub (h.ok.restrict i).lip j) h.ready d r hx]
  rfl

#print axioms Second.cash

end Torus.Pencil.Trio.Deeper
