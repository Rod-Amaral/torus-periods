import TorusFiveArborRectJoin
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

open scoped Nat
open Genuine

theorem nonnegative (hm:0<m) (H:Thin m d):Solved 1 m d:=by
  induction m using Nat.strongRecOn with
  | ind m ih=>
    by_cases h:m=1
    · subst m
      exact fun _ T K _=>simple T K
    obtain ⟨p,hp,D,B⟩:=peak hm h
    let r:=ordCompl[p] m
    let a:=m.factorization p
    have eq:p^a*r=m:=by rw [mul_comm];exact Nat.div_mul_cancel (Nat.ordProj_dvd m p)
    have C:(p^a).Coprime r:=(Nat.coprime_ordCompl hp hm.ne').pow_left a
    have small:r<m:=by
      refine lt_of_le_of_ne (Nat.ordCompl_le m p) ?_
      intro he
      have T:p∣r:=by rw [he];exact D
      exact Nat.not_dvd_ordCompl hp hm.ne' T
    have hr:0<r:=Nat.ordCompl_pos p hm.ne'
    have rd:r∣m:=Nat.ordCompl_dvd m p
    rw [←eq]
    apply Solved.join (Nat.pow_pos hp.pos) hr C
    by_cases U:r=1
    · rw [U]
      exact fun _ T K _=>single_factor hp T K
    let q:=r.minFac
    have Q:q.Prime:=Nat.minFac_prime U
    have V:q∣r:=Nat.minFac_dvd r
    have E:q≤p:=B q Q (V.trans rd)
    have O:p≠q:=by
      intro N
      exact Nat.not_dvd_ordCompl hp hm.ne' ((show p∣q from N ▸ dvd_refl _).trans V)
    have G:Room r (q-1):=by
      intro l L W
      have Z:q≤l:=Nat.minFac_le_of_dvd L.two_le W
      have:=Q.pos
      omega
    have K:=H p q hp Q D (V.trans rd) O
    exact Solved.extend hp hr G Q.pos (ih r small hr (H.lower rd)) (by omega) (by omega) a

theorem repair_all (hm:0<m) (T:Thin m d) (J:m*k≤V.card+d)
    (H:∀u:ℤ→ℤ,Local m u → (pick m u f V).card≤k):
    FullCount m k f V:=by
  have K:∀u:ℤ→ℤ,Local (1*m) u → (pick (1*m) u f V).card≤k:=by simpa only [one_mul] using H
  have B:=demand_positive (Nat.coprime_one_left m) K
  have D:=nonnegative hm T _ (demand_span (by decide:0<1) hm k f V) B (by
    rw [demand_mass (by decide) hm,one_mul];omega)
  simpa only [one_mul] using completed (Nat.coprime_one_left m) (by decide) hm D

theorem criterion_all (hm:0<m) (T:Thin m d) (J:m*k≤V.card+d):
    FullCount m k f V ↔ ∀u:ℤ→ℤ,Local m u → (pick m u f V).card≤k:=
  ⟨fun S _ L=>S.safe hm L,repair_all hm T J⟩

end Rect

end Torus.Projection.Energy.Fill
