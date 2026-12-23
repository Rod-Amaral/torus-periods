import TorusFiveArborFillCaps
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}

theorem different (H:Cap m n f) (J:2<V.card) :
    ∃i∈V,∃j∈V,(f i).2≠(f j).2 :=by
  by_contra! R
  obtain ⟨i,j,k,I,T,K,A,B,C⟩:=two_lt_card_iff.mp J
  exact H i j k A B C ⟨(f j).1-(f i).1,(f k).1-(f i).1,1,0,
    by simp,by simp [R j T i I],by simp,by simp [R k K i I]⟩

theorem normalize (hp:p.Prime) (H:Cap m n f) (J:2<V.card) :
    ∃(g:ι→Point) (l z:ℤ), (∀i∈V,(f i).1=(g i).1 ∧ (f i).2=l*(g i).2+z) ∧
       ∃i∈V,∃j∈V,Near.digit p g i≠Near.digit p g j:=by
  obtain ⟨i,I,j,T,U⟩:=different H J
  let z:=(f i).2
  let K (a:ℕ):=∀r∈V,(p:ℤ)^a∣(f r).2-z
  have E:∃a,¬K a:=by
    let x:=(f j).2-z
    refine ⟨x.natAbs,fun R=>?_⟩
    have X:(p:ℤ)^x.natAbs∣x:=R j T
    have Y:=Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr U.symm)) (Int.natAbs_dvd_natAbs.mpr X)
    rw [Int.natAbs_pow,Int.natAbs_natCast] at Y
    exact (Nat.lt_two_pow_self (n:=x.natAbs)).not_ge ((Nat.pow_le_pow_left hp.two_le _).trans Y)
  obtain ⟨a,A⟩:=Nat.exists_eq_succ_of_ne_zero
    (show Nat.find E≠0 by
      intro S
      have L:=Nat.find_spec E
      rw [S] at L
      exact L (by simp [K]))
  have B:K a:=by
    exact of_not_not (Nat.find_min E (show a<Nat.find E by omega))
  have C:¬K (a+1):=by change ¬K a.succ;rw [←A];exact Nat.find_spec E
  let l:=(p:ℤ)^a
  let g:=fun r:ι=>((f r).1,((f r).2-z)/l)
  have D (r) (R:r∈V):(f r).2=l*(g r).2+z:=by
    change (f r).2=l*(((f r).2-z)/l)+z
    rw [Int.mul_ediv_cancel' (B _ R),sub_add_cancel]
  refine ⟨g,l,z,fun r R=>⟨rfl,D r R⟩,?_⟩
  by_contra! L
  apply C
  intro r R
  have F:=L i I r R
  rw [Near.digit,Near.digit, ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at F
  have Z:(g i).2=0:=by simp [g,z]
  rw [Z,sub_zero] at F
  rw [D r R,add_sub_cancel_right,pow_succ]
  exact mul_dvd_mul_left _ F

end Genuine

end Torus.Projection.Energy.Fill
