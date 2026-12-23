import TorusFiveCodeBank
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem match_fixed {y:ℕ} (nr:r≠0) (li:l≠i)
    (w:matchAt 3 d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x))) :
    (3:ℤ)^d∣z (put l y)-z (put i x) ∧ ¬(3:ℤ)^(d+1)∣z (put l y)-z (put i x) := by
  rw [matchAt,Nat.cast_ofNat,show 0+1+d=d+1 by omega,pow_succ,mul_assoc] at w
  have v:=Int.modEq_iff_dvd.mp w
  refine ⟨(dvd_sub_right (dvd_mul_right _ _)).mp (dvd_trans (dvd_mul_right _ _) v),?_⟩
  intro g
  have p:=(dvd_sub_left g).mp v
  rw [pow_succ] at p
  have e:=(mul_dvd_mul_iff_left (by positivity:(3:ℤ)^d≠0)).mp p
  have a:((r.val*((put l y:ℤ)-put i x):ℤ):T)=0:=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr e
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val] at a
  exact mul_ne_zero nr (sub_ne_zero.mpr li) a

theorem clear_cross (h:Feasible 3 4 9 z) (act:Active (root 3 z))
    (li:l≠i) (eq:root 3 z l=root 3 z i)
    (A:Prefix 3 3 d (child z i)) (B:Prefix 3 3 d (child z l))
    (hd:0<d) (hx:x<3^3) (nr:r≠0) : cross 3 d r z i x=0 := by
  apply sum_eq_zero
  intro t _
  apply sum_eq_zero
  intro y hy
  apply ite_eq_right
  rintro ⟨ti,w⟩
  obtain ⟨v,u⟩:=match_fixed nr ti w
  have g:root 3 z t=root 3 z i:=by
    rw [←residue h.lip t y,←residue h.lip i x,ZMod.intCast_eq_intCast_iff]
    exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp ((show (3:ℤ)∣(3:ℤ)^d from
      dvd_pow_self _ hd.ne').trans v))
  have C:t=l:=by
    by_contra tl
    have d (k:T):root 3 z k=root 3 z i:=by
      have m:=mem_univ k
      rw [three t l i tl ti li] at m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact g
      · exact eq
      rfl
    obtain ⟨a,b,c⟩:=act
    exact c ((d a).trans (d b).symm)
  subst t
  have E:=h.critical_match (a:=2) (by decide) (by decide) A B li eq
  have pos:0<3^3:=by decide
  exact u (Int.modEq_iff_dvd.mp ((A.mod_put h.lip hx pos).trans
    (E.trans (B.mod_put h.lip pos (mem_range.mp hy)))))

#print axioms clear_cross

end Torus.Pencil.Trio
