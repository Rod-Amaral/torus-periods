import TorusFiveArborFillMarked
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


theorem Works.product (hm:0<m) (hn:0<n) (co:m.Coprime n) (D:Room n d)
    (M:Works m k d) (N:Works n k d) : Works (m*n) k d:=by
  intro α f V H L
  obtain ⟨W,K,F⟩:=N.marked hm hn co H
  rw [mul_assoc] at L
  obtain ⟨c,C⟩:=missing hm L (f:=f) 0
  obtain ⟨P,G⟩:=N _ _ _ (H.reduce hm hn co 0 c) C
  obtain ⟨x,y,J⟩:=F.focus hn D K (global hm co H G)
  have A:Abundant m k d f (pick n (fun h=>x*h+y) f V):=by
    rw [mul_comm m] at H
    exact H.reduce hn hm co.symm x y
  obtain ⟨Q,B⟩:=M _ _ _ A (J.1 x y J.2.1)
  obtain ⟨z,T,C,U,F⟩:=glue (r:=m) (s:=m) (u:=n) (v:=n)
    ((co.mul_right co).mul_left (co.mul_right co)) Q P
  refine ⟨z,?_⟩
  intro t c K
  rw [Pass,Nat.cast_mul,←Int.modEq_and_modEq_iff_modEq_mul
    (show (m:ℤ).natAbs.Coprime (n:ℤ).natAbs by simpa using co)] at K
  have E:Pass m t c z:=K.1
  have G:Pass n t c z:=K.2
  rw [pick_mul (u:=fun y=>t*y+c) (v:=fun y=>t*y+c) co (fun _=>.refl _) (fun _=>.refl _)]
  exact N.restore hm hn co H J (B _ _ (E.move ⟨T,C⟩)) _ _ (G.move ⟨U,F⟩)


open scoped Nat

theorem assemble (hm:0<m) (D:Room m d)
    (R:∀p:ℕ,p.Prime → p∣m → ∀a:ℕ,Works (p^a) k d) : Works m k d:=by
  induction m using Nat.strongRecOn with
  | ind m ih=>
    by_cases h:m=1
    · subst m;exact fun _ _ _=>one d _ _ _ _
    obtain ⟨p,hp,dvd⟩:=Nat.exists_prime_and_dvd h
    let _:Fact p.Prime:=⟨hp⟩
    let r:=ordCompl[p] m
    let a:=m.factorization p
    have eq:r*p^a=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m p)
    have co:r.Coprime (p^a):=(Nat.coprime_ordCompl hp hm.ne').symm.pow_right a
    have small:r<m:=by
      refine lt_of_le_of_ne (Nat.ordCompl_le m p) ?_
      intro he
      have h:p∣r:=by rw [he];exact dvd
      exact Nat.not_dvd_ordCompl hp hm.ne' h
    have hr:0<r:=Nat.ordCompl_pos p hm.ne'
    have rd:r∣m:=Nat.ordCompl_dvd m p
    have pd:p^a∣m:=Nat.ordProj_dvd m p
    exact eq ▸ Works.product hr (Nat.pow_pos hp.pos) co (fun q h w=>D q h (w.trans pd))
      (ih r small hr (fun q h w=>D q h (w.trans rd)) (fun q h w=>R q h (w.trans rd))) (R p hp dvd a)


end Torus.Projection.Energy.Fill
