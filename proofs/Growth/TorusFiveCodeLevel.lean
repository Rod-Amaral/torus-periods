import TorusFiveCodeApart
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable (h:Twice z i l)
include h

theorem Twice.flat : ¬Active (root 3 (rebased z i)) := by
  rintro ⟨s,t,u⟩
  apply u
  rw [←residue h.base.lip s 0,←residue h.base.lip t 0,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
  have hs:=put_lt s (by decide:0<3^2)
  have ht:=put_lt t (by decide:0<3^2)
  have g:=h.start _ hs _ ht
  rw [cut_diff (Lip.sub h.valid.lip i) h.ready hs ht,pow_succ',mul_dvd_mul_iff_left
    (by decide:((3:ℕ):ℤ)≠0),pow_one] at g
  exact g

theorem Twice.stable : Prefix 3 3 2 (rebased z i) := by
  have v:¬Quiet 3 3 (rebased z i):=not_quiet (a:=1) (by decide) ⟨h.base.lip,h.base.free⟩
  exact h.base.live_join h.flat (Below.no_exit (by decide) h.base le_rfl .start v h.flat)
    (fun s=>fixed_low (Lip.sub h.base.lip s) (h.fund.flat_all h.base h.flat s) 1)

theorem Twice.another : Prefix 3 3 3 (child z i) := by
  intro x hx y hy
  rw [cut_diff (Lip.sub h.valid.lip i) h.ready hx hy,pow_succ']
  exact mul_dvd_mul_left _ (h.stable _ hx _ hy)

theorem Twice.bal : balanced (rebased z i) :=h.full h.another h.symm.another

omit h in
theorem twolive (f:Feasible 3 3 7 z) (flat:¬Active (root 3 z))
    (all:∀i:T,¬Active (root 3 (child z i))) (s t:T) :
    Active (root 3 (child (child z s) t)) := by
  have v:¬Quiet 3 3 z:=not_quiet (a:=1) (by decide) ⟨f.lip,f.free⟩
  have w:=Below.no_exit (by decide) f le_rfl .start v flat s
  have g:=Below.no_exit (by decide) f le_rfl (Below.start.branch s) w (all s) t
  exact Classical.byContradiction fun k=>g
    (all_quiet ((f.restrict s).restrict t).lip k (fun _=>zero_quiet 3 _))

#print axioms Twice.bal

end Torus.Pencil.Trio
