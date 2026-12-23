import TorusFivePinJoin
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ}

structure Duo (A N:ℕ) (Z:ℕ→ℤ) (a n:ℕ) (z:ℕ→ℤ) (i j t:T) : Prop where
  win:Window A N Z a n z
  active:Active (root 3 (child z i))
  ne:t≠j
  same:color z i t=color z i j

variable (h:Duo A N Z a n z i j t)
include h

theorem Duo.fixed (l:T) (li:l≠i) (hx:x<3^(a+4)) :
    z (put l x) ≡ z (put i (put j 0)) [ZMOD (3:ℤ)^(a+3)] := by
  have B:=h.win.ordinary h.active li
  exact (B.mod_put h.win.valid.lip hx (Nat.pow_pos (prime 3).pos)).trans
    (h.win.vote h.active h.ne h.same li B (by omega))

theorem Duo.outside (hx:x<3^(a+3)) (hd:d≤a+2) (nr:r≠0) :
    cross (a+4) d r z i (put j x)=0:=by
  apply sum_eq_zero
  intro l _
  apply sum_eq_zero
  intro y hy
  apply ite_eq_right
  rintro ⟨li,m⟩
  have b:=h.win.share h.active h.ne h.same j (.inl rfl) hx
  have g:=h.fixed l li (mem_range.mp hy)
  exact (match_fixed nr li m).2 (Int.modEq_iff_dvd.mp
    ((b.of_dvd (pow_dvd_pow _ (by omega))).trans (g.symm.of_dvd (pow_dvd_pow _ (by omega)))))

theorem Duo.ready : Quiet 3 (a+3) (child (child z i) j) :=
  no_second (h.win.valid.restrict i).lip (h.win.valid.restrict i).free h.active j

theorem Duo.low : Prefix 3 (a+3) (a+2) (child (child z i) j) :=
  Below.ternary_branch h.win.top h.win.bound (h.win.sub.branch i) h.active h.ne h.same

theorem Duo.inside (hx:x<3^(a+3)) (hd:0<d) (le:d≤a+2) (nr:r≠0) :
    cross (a+3) d r (child z i) j x=0:=by
  have u:=h.win.valid.restrict i
  rw [only_pair u.lip h.active h.ne h.same hd]
  apply sum_eq_zero
  intro y hy
  apply ite_eq_right
  intro m
  have p:=Below.ternary_branch h.win.top h.win.bound (h.win.sub.branch i) h.active h.ne.symm h.same.symm
  have f:=h.win.close h.active h.ne h.same le
  have pos:=Nat.pow_pos (by decide:0<3) (n:=a+3)
  exact (match_fixed nr h.ne m).2 (Int.modEq_iff_dvd.mp
    (((h.low.lower le).mod_put u.lip hx pos).trans
      (f.trans ((p.lower le).mod_put u.lip pos (mem_range.mp hy)))))

theorem Duo.cash (hx:x<3^(a+3)) (nr:r≠0) (le:d+1≤a+2) :
    load (a+5) (d+1) r z (put i (put j x))=3*(3*load (a+3) d r (shift a (child z i) j) x) := by
  rw [load_step h.win.valid.lip,h.outside hx le nr,zero_add,load_step (h.win.valid.restrict i).lip,
    h.inside hx (Nat.succ_pos d) le nr,zero_add,
    shift_load (Lip.sub (h.win.valid.restrict i).lip j) h.ready d r hx]
  rfl


theorem Duo.live : ¬Quiet 3 (a+3) (shift a (child z i) j) :=h.win.awake h.active h.ne h.same

theorem Duo.pre : Prefix 3 (a+3) (a+1) (shift a (child z i) j) := by
  intro x hx y hy
  have g:=h.low x hx y hy
  rw [cut_diff (Lip.sub (h.win.valid.restrict i).lip j) h.ready hx hy,pow_succ'] at g
  exact (mul_dvd_mul_iff_left (by decide:((3:ℕ):ℤ)≠0)).mp g

theorem Duo.sub : Below 3 A N Z (a+3) (n+6+(a+1)) (shift a (child z i) j) := by
  have v:Below 3 A N Z (a+5) (n+6+(a+1)+3) z:=by
    rw [show n+6+(a+1)+3=n+4+5+(a+1) by omega]
    exact h.win.sub
  exact ((v.branch i).branch j).lower h.ready

#print axioms Duo.sub
#print axioms Duo.cash

end Torus.Pencil.Trio.Deeper
