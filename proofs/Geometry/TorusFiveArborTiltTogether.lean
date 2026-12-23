import TorusFiveArborTiltInheritCap
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
variable {α:Type} {h:Finset ι→α} {u v:ℤ→ℤ}

open scoped Nat

def Together (m:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  ∀i∈V,∀j∈V,∀d:ℕ,d∣m → (f i).2 ≡ (f j).2 [ZMOD d] → (f i).1 ≡ (f j).1 [ZMOD d]

theorem Together.restrict (H:Together m f V) (D:d∣m):Together d f V:=
  fun i I j J b B=>H i I j J b (B.trans D)

theorem Together.power (hp:p.Prime) (H:Together (p^a) f V):
    ∃u:ℤ→ℤ,Local (p^a) u ∧ pick (p^a) u f V=V:=by
  induction a with
  | zero=>exact ⟨_,constant _ 0,by simp [pick,Int.modEq_iff_dvd]⟩
  | succ a ih=>
    have D:p^a∣p^(a+1):=pow_dvd_pow _ (Nat.le_succ a)
    obtain ⟨u,U,E⟩:=ih (H.restrict D)
    let T (c:ZMod (p^(a+1))) (i:ι):Prop:=i∈V ∧ ((f i).2:ZMod (p^(a+1)))=c
    let _:NeZero (p^(a+1)):=⟨(Nat.pow_pos hp.pos).ne'⟩
    let w (c:ZMod (p^(a+1))):ℤ:=if h:∃i,T c i then (f h.choose).1 else u c.val
    let v (x:ℤ):=w x
    have old (x:ℤ):v x ≡ u x [ZMOD ↑(p^a:ℕ)]:=by
      unfold v w
      split
      next h=>
        have K:=h.choose_spec
        have J:h.choose∈pick (p^a) u f V:=by rw [E];exact K.1
        exact ((mem_filter.mp J).2).trans (U _ (dvd_refl _) _ _
          (((ZMod.intCast_eq_intCast_iff ..).mp K.2).of_dvd (Int.natCast_dvd_natCast.mpr D)))
      apply U _ (dvd_refl _)
      apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr D)
      rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
    refine ⟨v,?_,?_⟩
    · intro d hd x y B
      obtain ⟨b,hb,rfl⟩:=(Nat.dvd_prime_pow hp).mp hd
      by_cases last:b=a+1
      · subst b
        have K:=(ZMod.intCast_eq_intCast_iff ..).mpr B
        unfold v
        rw [K]
      have G:p^b∣p^a:=pow_dvd_pow _ (by omega)
      have I:=Int.natCast_dvd_natCast.mpr G
      exact ((old x).of_dvd I).trans ((U _ G x y B).trans ((old y).of_dvd I).symm)
    unfold pick
    apply filter_true_of_mem
    intro i hi
    have K:∃j,T ((f i).2:ZMod (p^(a+1))) j:=⟨i,hi,rfl⟩
    unfold v w
    rw [dite_eq_left K]
    exact H i hi _ K.choose_spec.1 _ (dvd_refl _)
      (((ZMod.intCast_eq_intCast_iff ..).mp K.choose_spec.2).symm)

theorem Together.realize (hm:0<m) (H:Together m f V):
    ∃u:ℤ→ℤ,Local m u ∧ pick m u f V=V:=by
  induction m using Nat.strongRecOn with
  | ind m ih=>
    by_cases one:m=1
    · subst m
      exact ⟨_,constant _ 0,by simp [pick,Int.modEq_iff_dvd]⟩
    obtain ⟨p,hp,dvd⟩:=Nat.exists_prime_and_dvd one
    let r:=ordCompl[p] m
    let a:=m.factorization p
    have eq:r*p^a=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m p)
    have co:r.Coprime (p^a):=(Nat.coprime_ordCompl hp hm.ne').symm.pow_right a
    have small:r<m:=by
      refine lt_of_le_of_ne (Nat.ordCompl_le m p) ?_
      intro he
      have h:p∣r:=by rw [he];exact dvd
      exact Nat.not_dvd_ordCompl hp hm.ne' h
    obtain ⟨u,U,E⟩:=ih r small (Nat.ordCompl_pos p hm.ne') (H.restrict (Nat.ordCompl_dvd m p))
    obtain ⟨v,L,J⟩:=(H.restrict (Nat.ordProj_dvd m p)).power hp
    obtain ⟨w,W,F⟩:=merge (V:=V) (f:=f) co U L
    rw [E,J,eq] at F
    exact ⟨w,eq ▸ W,F⟩

#print axioms Together.realize

end Rigid

end Torus.Projection
