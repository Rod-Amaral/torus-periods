import TorusFiveArborOrbitRayTwin
namespace Torus.Duplex.Partial
open Digits Ovals Finset Near
variable {p a b k t n d L:ℕ}

theorem small_three (hp:p.Prime) (big:41≤p) (H:IsPeriod (6*p) L)
    (low:L.factorization 3≤b+1) (a:ℕ):
    tau (6*p) (2^a*3^(b+1)*p)=3*tau (2*p) (2^a*p):=by
  have E:2*p*3^1=6*p:=by ring
  have C:=co3 hp big a
  have D:=amplifies_of_period Nat.prime_three (show 0<2*p by omega) (by decide:0<1)
    (C.of_dvd_left (dvd_mul_right _ _)) (by rw [E];omega) (by rw [E];exact H) low
  have h:=D.up Nat.prime_three (show 0<2*p by omega) (by have :=hp.pos;positivity) C
    (by rw [E];omega) (le_refl _)
  rwa [E,show 2^a*p*3^(b+1)=2^a*3^(b+1)*p by ring,pow_one] at h

def west_loss (a p:ℕ):=3*(p+2-2^a)

theorem beyond_three (P:p.Prime) (D:2^a≤p+1) (Y:129*west_loss a p+257≤p)
    (T:2^a+2*3^b<4*(p+1-west_loss a p) ∨ 9*2^a+13*3^b<30*(p+1-west_loss a p))
    (H:IsPeriod (6*p) L):b+1<L.factorization 3:=by
  by_contra! h
  have B:=Twin.prime_lower P (by omega) D
  have E:=small_three P (by omega) H h a
  have F:=six_linear (a:=a) (b:=b) P Y (by unfold west_loss;omega)
  omega

theorem beyond_three_exact (P:p.Prime) (D:2^a≤p+1) (Y:129*west_loss a p+257≤p)
    (T:2^a+2*3^mid p<4*(p+1-west_loss a p) ∨
       9*2^a+13*3^mid p<30*(p+1-west_loss a p)):
    mid p+1<(exactFormula (6*p)).factorization 3:=by
  have H:=closed_all_widths (6*p) (by omega)
  rw [detFormula_eq] at H
  exact beyond_three P D Y T ((setPeriod_iff (by omega)).mp H.1.1)

end Torus.Duplex.Partial
