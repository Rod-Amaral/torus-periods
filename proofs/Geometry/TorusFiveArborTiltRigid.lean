import TorusFiveArborTiltFold
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
variable {α:Type} {h:Finset ι→α} {u v:ℤ→ℤ}

open scoped Nat

theorem merge (co:m.Coprime n) (U:Local m u) (R:Local n v):
    ∃w:ℤ→ℤ,Local (m*n) w ∧ pick (m*n) w f V=pick n v f (pick m u f V):=by
  have K (x:ℤ):∃y:ℤ,y ≡ u x [ZMOD m] ∧ y ≡ v x [ZMOD n]:=by
    obtain ⟨z,T,_,L,_⟩:=glue (r:=m) (s:=m) (u:=n) (v:=n)
      ((co.mul_right co).mul_left (co.mul_right co)) (u x,0) (v x,0)
    exact ⟨_,T,L⟩
  choose w W Z using K
  refine ⟨w,?_,pick_mul co W Z⟩
  intro d D x y E
  have F:=(Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime co).mpr D
  have G:=(co.gcd_both d d)
  rw [←F,Nat.cast_mul,←Int.modEq_and_modEq_iff_modEq_mul (by simpa using G :
    (↑(d.gcd m):ℤ).natAbs.Coprime (↑(d.gcd n):ℤ).natAbs)]
  have J (l:ℕ) (g:ℤ→ℤ) (A:Local l g) (B:∀z,w z ≡ g z [ZMOD l]):
      w x ≡ w y [ZMOD ↑(d.gcd l)]:=by
    have I:=Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d l)
    exact ((B x).of_dvd I).trans ((A _ (Nat.gcd_dvd_right d l) x y
      (E.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d l)))).trans
        ((B y).of_dvd I).symm)
  exact ⟨J _ _ U W,J _ _ R Z⟩

theorem Stable.restrict (B:Stable (m*n) f V h) (co:m.Coprime n) (U:Local m u):
    Stable n f (pick m u f V) h:=by
  intro l r L R
  obtain ⟨a,A,T⟩:=merge (V:=V) (f:=f) co U L
  obtain ⟨b,K,E⟩:=merge (V:=V) (f:=f) co U R
  rw [←T,←E]
  exact B _ _ A K

theorem constant (m:ℕ) (c:ℤ):Local m (fun _=>c):=fun _ _ _ _ _=>.refl _

theorem Stable.all (hm:0<m) (B:Stable m f V h) (U:Local m u)
    (N:(pick m u f V).Nonempty):
    ∃x:ℤ,(pick m (fun _=>x) f V).Nonempty ∧
      h (pick m u f V)=h (pick m (fun _=>x) f V):=by
  induction m using Nat.strongRecOn generalizing V with
  | ind m ih=>
    by_cases one:m=1
    · subst m
      refine ⟨0,?_,?_⟩
      · simpa [pick,Int.modEq_iff_dvd] using N
      simp [pick,Int.modEq_iff_dvd]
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
    have D:=U.restrict (Nat.ordCompl_dvd m p)
    have G:=U.restrict (Nat.ordProj_dvd m p)
    have B₁:Stable (r*p^a) f V h:=by rwa [eq]
    have B₂:Stable (p^a*r) f V h:=by rwa [mul_comm,eq]
    have E:pick m u f V=pick (p^a) u f (pick r u f V):=by
      rw [←eq];exact pick_mul co (fun _=>.refl _) (fun _=>.refl _)
    rw [E] at N ⊢
    obtain ⟨x,X,Y⟩:=(B₁.restrict co D).power hp G N
    rw [pick_comm] at X
    obtain ⟨c,C,T⟩:=ih r small (Nat.ordCompl_pos p hm.ne')
      (B₂.restrict co.symm (constant _ x)) D X
    obtain ⟨z,F,_,L,_⟩:=glue (r:=r) (s:=r) (u:=p^a) (v:=p^a)
      ((co.mul_right co).mul_left (co.mul_right co)) (c,0) (x,0)
    refine ⟨z.1,?_⟩
    have J:pick m (fun _=>z.1) f V=pick r (fun _=>c) f (pick (p^a) (fun _=>x) f V):=by
      rw [←eq,pick_comm]
      exact pick_mul co (fun _=>F) (fun _=>L)
    rw [J]
    rw [pick_comm (fun _=>x) u] at Y
    exact ⟨C,Y.trans T⟩

#print axioms Stable.all

end Rigid

end Torus.Projection
