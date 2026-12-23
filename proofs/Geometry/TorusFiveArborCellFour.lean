import TorusFiveArborCellFill
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

variable {j l t u:ZMod p} {n:ℕ}

theorem sharedThree (ha:0<a) (H:Feasible p (a+3) (heightIndex p (a+1)+4) z)
    (flat:¬Active (root p z)) (V:Active (root p (child z i)))
    (li:l≠i) (other:Active (root p (child z l)))
    (C:root p (child z i) j=root p (child z i) t)
    (W:root p (child z i) j=root p (child z l) u):
    child z i (put j 0)≡child z i (put t 0) [ZMOD (p:ℤ)^2]:=by
  have K:=put_lt u (Nat.pow_pos (prime p).pos (n:=a+1))
  have J:=entryShare ha H flat V li other li K (entryTwo H.lip flat W)
  have T:=entryShare ha H flat V li other li K (entryTwo H.lip flat (C.symm.trans W))
  have D:=J.trans T.symm
  rw [Int.modEq_iff_dvd,dy H.lip,pow_succ'] at D
  exact Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp D)

theorem coveredThree (H:Feasible p (a+3) (n+3) z)
    (flat:¬Active (root p z)) (V:Active (root p (child z i)))
    (tj:t≠j) (C:root p (child z i) j=root p (child z i) t)
    (all:∀r:ZMod p,r≠0 → cross 1 1 r z i j.val≠0):
    child z i (put j 0)≡child z i (put t 0) [ZMOD (p:ℤ)^2]:=by
  have U:=H.restrict i
  have e:child z i (put j 0)≡child z i (put t 0) [ZMOD p]:=by
    rw [←ZMod.intCast_eq_intCast_iff,residue U.lip,residue U.lip]
    exact C
  obtain ⟨c,hc⟩:=Int.modEq_iff_dvd.mp e
  by_contra no
  have nc:(c:ZMod p)≠0:=by
    intro zz
    apply no
    rw [Int.modEq_iff_dvd,hc,sq]
    apply mul_dvd_mul_left
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp zz
  let r:=(c:ZMod p)/(t-j)
  have nr:r≠0:=div_ne_zero nc (sub_ne_zero.mpr tj)
  have pos:=Nat.pow_pos (prime p).pos (n:=a+1)
  have F:=no_internal H flat nr (all r nr) V pos
  rw [load_step U.lip] at F
  apply no_match tj pos (show cross (a+1) 1 r (child z i) j 0=0 by omega)
  rw [matchAt,hc,pow_one,show 0+1+1=2 by decide,mul_assoc,sq]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr tj)).symm

theorem entryFour (ha:0<a)
    (H:Feasible p (a+3) (heightIndex p (a+1)+4) z)
    (flat:¬Active (root p z)) (V:Active (root p (child z i)))
    (li:l≠i) (other:Active (root p (child z l))) (tj:t≠j)
    (E:child z i (put j 0)≡child z i (put t 0) [ZMOD (p:ℤ)^2])
    (hx:x<p^(a+1)) (hy:y<p^(a+1)):
    z (put i (put j x)) ≡ z (put i (put t y)) [ZMOD (p:ℤ)^4]:=by
  have F:=(H.restrict i).same_next ha (le_refl _) (entryPrefix H flat V li other j)
    (entryPrefix H flat V li other t) tj E
  refine (entryMod H flat V li other j hx).trans (Int.ModEq.trans ?_
    (entryMod H flat V li other t hy).symm)
  rw [Int.modEq_iff_dvd,dy H.lip,pow_succ']
  exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp F)

#print axioms sharedThree
#print axioms coveredThree
#print axioms entryFour

end Torus.Pencil.Arbor
