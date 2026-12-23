import TorusFiveArborTiltCRT
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

open scoped Nat

theorem Local.restrict {u:ℤ→ℤ} (U:Local m u) (D:d∣m):Local d u:=
  fun b h=>U b (h.trans D)

theorem Local.compatible {u:ℤ→ℤ} (U:Local m u) (D:p^a∣m):Compatible p a u:=by
  intro d hd x y
  simpa only [Nat.cast_pow] using U (p^d) ((pow_dvd_pow p hd).trans D) x y

theorem AffineTest.localPower (hp:p.Prime) (H:AffineTest (p^a) k f V) {u:ℤ→ℤ}
    (U:Compatible p a u):(pick (p^a) u f V).card=k:=by
  have g:=((affine_iff.mp H).partition hp).universal u U
  rw [←g]
  congr 1
  ext i
  rw [pick,mem_filter,mem_filter,Picks,Nat.cast_pow]

theorem pick_comm (u v:ℤ→ℤ):
    pick m u f (pick n v f V)=pick n v f (pick m u f V):=by
  ext i
  simp only [pick,mem_filter]
  tauto

theorem AffineTest.every (hm:0<m) (H:AffineTest m k f V) {u:ℤ→ℤ}
    (U:Local m u):(pick m u f V).card=k:=by
  induction m using Nat.strongRecOn generalizing V with
  | ind m ih=>
    by_cases one:m=1
    · subst m
      simpa [pick,Int.modEq_iff_dvd] using H 0 0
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
    have R:AffineTest (r*p^a) k f V:=by rwa [eq]
    have K:AffineTest r k f (pick (p^a) u f V):=by
      intro t c
      rw [pick_comm]
      exact (R.reduce co t c).localPower hp (U.compatible (Nat.ordProj_dvd m p))
    have L:=ih r small (Nat.ordCompl_pos p hm.ne') K (U.restrict (Nat.ordCompl_dvd m p))
    rw [←eq,pick_mul (u:=u) (v:=u) co (fun _=>.refl _) (fun _=>.refl _),pick_comm]
    exact L

theorem all_choices (hm:0<m):AffineTest m k f V ↔ ∀u:ℤ→ℤ,Local m u → (pick m u f V).card=k:=by
  constructor
  · exact fun H _ U=>H.every hm U
  intro H t c
  exact H _ (fun _ _ _ _ e=>(e.mul_left t).add_right c)

#print axioms AffineTest.every
#print axioms all_choices

end Torus.Projection
