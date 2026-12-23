import TorusFiveArborRealMixed
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}


variable {g:κ→Point} {U:Finset κ} {A B:Point}

open scoped Nat

def Within (m d:ℕ) :=
  ∀p:ℕ,p.Prime → ∀a:ℕ,0<a → ∀r:ℕ,r*p^a=m → r.Coprime p → p^a=2 ∨ d<edge p a

def Sparse (m d:ℕ) :=
  ∀p q:ℕ,p.Prime → q.Prime → p∣m → q∣m → p≤d → q≤d → p=q

theorem Within.lower (A:Within (m*n) d) (co:m.Coprime n):Within m d:=by
  intro p P a L r E R
  have K:p∣m:=by rw [←E];exact dvd_mul_of_dvd_right (dvd_pow_self _ L.ne') _
  exact A p P a L (r*n) (by rw [←E];ring)
    (R.mul_left (co.symm.of_dvd (dvd_refl n) K))

theorem Sparse.lower (A:Sparse m d) (D:r∣m):Sparse r d:=
  fun p q P Q U V=>A p q P Q (U.trans D) (V.trans D)

theorem restore_all (hm:0<m) (A:Within m d) (B:Sparse m d):Restores m d:=by
  induction m using Nat.strongRecOn with
  | ind m ih=>
    by_cases h:m=1
    · subst m
      exact from_works (by decide) (fun _ _ _=>one d _ _ _ _)
    obtain ⟨p,hp,dvd,D⟩:∃p:ℕ,p.Prime ∧ p∣m ∧ (d<p ∨ ∀q:ℕ,q.Prime → q∣m → q=p):=by
      by_cases W:∃p:ℕ,p.Prime ∧ p∣m ∧ d<p
      · obtain ⟨p,P,M,L⟩:=W
        exact ⟨p,P,M,.inl L⟩
      push Not at W
      obtain ⟨p,P,M⟩:=Nat.exists_prime_and_dvd h
      exact ⟨p,P,M,.inr fun q Q N=>B _ _ Q P N M (W q Q N) (W p P M)⟩
    let _:Fact p.Prime:=⟨hp⟩
    let r:=ordCompl[p] m
    let a:=m.factorization p
    have eq:r*p^a=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m p)
    have ha:0<a:=hp.factorization_pos_of_dvd hm.ne' dvd
    have C:r.Coprime p:=(Nat.coprime_ordCompl hp hm.ne').symm
    have co:=C.pow_right a
    have small:r<m:=by
      refine lt_of_le_of_ne (Nat.ordCompl_le m p) ?_
      intro he
      have h:p∣r:=by rw [he];exact dvd
      exact Nat.not_dvd_ordCompl hp hm.ne' h
    have hr:0<r:=Nat.ordCompl_pos p hm.ne'
    have rd:r∣m:=Nat.ordCompl_dvd m p
    have P:=guaranteed hp ha (A p hp a ha r eq C)
    rcases D with D|D
    · have R:Room (p^a) d:=by
        intro q Q M
        have E:=Q.dvd_of_dvd_pow M
        rwa [(Nat.prime_dvd_prime_iff_eq Q hp).mp E]
      have T:=ih r small hr (Within.lower (by rwa [eq]) co) (B.lower rd)
      exact eq ▸ Restores.product hr (Nat.pow_pos hp.pos) co R T P
    have E:r=1:=by
      by_contra W
      obtain ⟨q,Q,M⟩:=Nat.exists_prime_and_dvd W
      have F:p∣r:=by rw [←D q Q (M.trans rd)];exact M
      exact Nat.not_dvd_ordCompl hp hm.ne' F
    rw [E,one_mul] at eq
    rwa [←eq]

end Genuine

end Torus.Projection.Energy.Fill
