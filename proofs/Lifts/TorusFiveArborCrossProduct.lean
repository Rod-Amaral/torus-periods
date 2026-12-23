import TorusFiveArborCrossHalf
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

theorem limits (hp:p.Prime) (hq:q.Prime) (hr:0<r)
    (C:r.Coprime (p^a)) (D:r.Coprime (q^b)) (M:(p^a).Coprime (q^b))
    (R:Safe (p^a) 2 m) (S:Safe (q^b) 2 n) (L:d<m+n+2)
    (A:Half (r*p^a) (q^b) 2 f V) (E:Half (r*q^b) (p^a) 2 f V)
    (U:Local (r*(p^a*q^b)) u) (J:r*(p^a*q^b)*2≤V.card+d):
    (pick (r*(p^a*q^b)) u f V).card≤2:=by
  have K:=U.restrict (dvd_mul_right r _)
  have G:=U.restrict (dvd_mul_left (p^a*q^b) r)
  have X:=A.budget hr (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos) C K J
  rw [pick_mul (C.mul_right D) (u:=u) (v:=u) (fun _=>.refl _) (fun _=>.refl _),
    pick_mul M (u:=u) (v:=u) (fun _=>.refl _) (fun _=>.refl _)]
  by_contra! Z
  have B:=both hp hq (A.down C K) (E.down D K) R S
    (G.restrict (dvd_mul_right _ _)) (G.restrict (dvd_mul_left _ _)) Z
  omega

theorem product (hp:p.Prime) (hq:q.Prime) (hr:0<r)
    (C:r.Coprime (p^a)) (D:r.Coprime (q^b)) (M:(p^a).Coprime (q^b))
    (R:Safe (p^a) 2 m) (S:Safe (q^b) 2 n) (L:d<m+n+2)
    (A:Secure (r*p^a) d) (E:Secure (r*q^b) d):
    Secure (r*(p^a*q^b)) d:=by
  intro ι f h H B V T u U
  have W:=Nat.pow_pos hp.pos (n:=a)
  have Y:=Nat.pow_pos hq.pos (n:=b)
  have J:r*(p^a*q^b)*2≤V.card+d:=by rwa [mul_comm _ 2]
  apply limits hp hq hr C D M R S L _ _ U J
  · rw [show r*(p^a*q^b)=q^b*(r*p^a) by ring] at B T
    exact inherited Y (Nat.mul_pos hr W) (D.symm.mul_right M.symm) A H B T
  rw [show r*(p^a*q^b)=p^a*(r*q^b) by ring] at B T
  exact inherited W (Nat.mul_pos hr Y) (C.symm.mul_right M) E H B T

theorem mixed (hp:p.Prime) (hq:q.Prime) (N:p≠q)
    (ha:0<a) (hb:0<b) (D:p^a=2 ∨ d<edge p a) (E:q^b=2 ∨ d<edge q b)
    (L:d<loss p+loss q+2):
    Secure (p^a*q^b) d:=by
  have A:=(guaranteed hp ha D).secure (Nat.pow_pos hp.pos)
  have B:=(guaranteed hq hb E).secure (Nat.pow_pos hq.pos)
  have T:=((Nat.coprime_primes hp hq).mpr N).pow_left a |>.pow_right b
  simpa only [one_mul] using product hp hq (by decide:0<1) (Nat.coprime_one_left _)
    (Nat.coprime_one_left _) T (at_power_loss hp a) (at_power_loss hq b) L
    (by simpa only [one_mul] using A) (by simpa only [one_mul] using B)

end Crossing

end Torus.Projection.Energy.Fill
