import TorusFiveArborOrbitRayGroveWidth
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}


theorem scale_wide (R:2≤r) (A:3≤n) (L:4096*r+2048≤p) (E:c+d=r*(p+1))
    (W:64*r*(r*n*d)≤c):384*d≤p+1 ∧ 129*(d+8*r)+257≤p:=by
  have B:384≤64*r*n:=by nlinarith
  have H:r*(64*r*n*d)≤r*(p+1):=by
    rw [←E]
    exact (by have :=W.trans (Nat.le_add_right c d);nlinarith only [this])
  have Y:=(Nat.mul_le_mul_right d B).trans (Nat.le_of_mul_le_mul_left H (by omega))
  omega

theorem many_fit (R:2≤r) (A:3≤n) (L:4096*r+2048≤p) (E:q^(k+1)+d=r*(p+1))
    (W:64*r*(r*n*d)≤q^(k+1)) (O:Ordered r) (U:Ready r q) (H:aligned r (64*r) (q^k)):
    Fits r p d (p+1+n*d):=by
  have G:=scale_wide R A L E W
  obtain ⟨_,X,Y⟩:=precision R (by omega:0<n) E W
  intro l D
  obtain ⟨j,J⟩:=second_scale R U H D
  rw [show 16*r=4*(4*r) by ring] at X Y J
  have M:=close.trans (by omega) X J
  have B:=close.trans (by omega) Y J
  have V:=Nat.div_le_self d (ordCompl[l] r)
  constructor
  · have :=Nat.le_of_dvd (show 0<r by omega) (Nat.ordProj_dvd r l)
    omega
  exact scale_fit (Nat.mem_primeFactors.mp D).1 R (O _ D) (prior_bound D) M B
    (Nat.sub_le_sub_left V _)
end Torus.High
