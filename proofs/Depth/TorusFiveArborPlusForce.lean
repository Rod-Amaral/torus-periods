import TorusFiveArborPlusProduct
namespace Torus.Duplex.Partial
open Digits Ovals Finset
variable {p a b k t n u v w : ℕ}

variable {L d:ℕ}
theorem small_two (hp:p.Prime) (big:41≤p) (H:IsPeriod (6*p) L)
    (low:L.factorization 2≤a) (b:ℕ):
    tau (6*p) (2^a*3^(b+1)*p)=2*tau (3*p) (3^(b+1)*p):=by
  have E:3*p*2^1=6*p:=by ring
  have C:=co2 hp big (b+1)
  have D:=amplifies_of_period Nat.prime_two (show 0<3*p by omega) (by decide:0<1)
    (C.of_dvd_left (dvd_mul_right _ _)) (by rw [E];omega) (by rw [E];exact H) low
  have h:=D.up Nat.prime_two (show 0<3*p by omega) (by have :=hp.pos;positivity) C
    (by rw [E];omega) (le_refl a)
  rwa [E,show 3^(b+1)*p*2^a=2^a*3^(b+1)*p by ring,pow_one] at h

theorem obstruction (hp:p.Prime) (large:37*(7*d+10)+24≤p) (few:d<12)
    (labels:u+v≤p+1) (room:u+w≤3^b) (slots:v≤3*w)
    (many:6*(p+1)≤2*(3*u+2*v)+d)
    (tight:2^a+2*3^b<4*(p+1-d) ∨ 9*2^a+13*3^b<30*(p+1-d))
    (H:IsPeriod (6*p) L) : a<L.factorization 2 := by
  by_contra! h
  have B:=at_three hp (by omega) labels room slots
  have D:=small_two hp (by omega) H h b
  have F:=six_partial (a:=a) (b:=b) hp large few (by omega)
  omega

theorem beyond_peak (hp:p.Prime) (big:2984≤p) (near:p+1≤3^b+3)
    (tight:2^a+2*3^b<4*(p+1-10) ∨ 9*2^a+13*3^b<30*(p+1-10))
    (H:IsPeriod (6*p) L) : a<L.factorization 2 :=
  obstruction (u:=p+1-5) (v:=5) (w:=2) (d:=10) hp (by omega) (by decide)
    (by omega) (by omega) (by decide) (by omega) tight H

end Torus.Duplex.Partial
