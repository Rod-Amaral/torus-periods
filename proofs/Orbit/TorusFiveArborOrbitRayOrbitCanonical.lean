import TorusFiveArborOrbitRayOrbitUpper
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem compressed (R:2≤r) (P:p.Prime) (X:2≤x) (V:p+1≤64*x)
    (wide:129*(d+8*r)+257≤p) (Y:x≤p+1-d)
    (N:0<s) (C:(r*s).Coprime p) (T:r*(p+1)≤tau (r*p) (s*p)+d):
    ∃z∈(guard r).divisors,seed r x*z∣s ∧
      tau (r*p) (s*p)=tau (r*p) (seed r x*z*p) ∧ Labels r (seed r x*z) (p+1-d):=by
  let h:=s.gcd (p*(seed r x*guard r))
  have D:h∣s:=Nat.gcd_dvd_left ..
  have I:h∣p*(seed r x*guard r):=Nat.gcd_dvd_right ..
  have U:=Nat.pos_of_dvd_of_pos D N
  have B:=C.of_dvd_left (Nat.mul_dvd_mul_left r D)
  have G:=(B.of_dvd_left (dvd_mul_left ..)).dvd_of_dvd_mul_left I
  have M:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (show 0<r by omega))
  have E:tau (r*p) (s*p)=tau (r*p) (h*p):=by
    have Q:=(guarded R P X V wide).reduce M (Nat.mul_pos N P.pos)
    rw [show p^2*(seed r x*guard r)=p*(seed r x*guard r)*p by ring,Nat.gcd_mul_right] at Q
    exact Q
  rw [E] at T
  have J:=seed_force P (by omega:0<r) wide Y h U B T
  let _ : Fact p.Prime:=⟨P⟩
  let _ : NeZero r:=⟨by omega⟩
  have W:=linear_labels P U wide (B.mul_right B) T
  obtain ⟨z,Z⟩:=J
  rw [Z] at G D E W
  exact ⟨z,Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left (seed_pos ..)).mp G,(guard_pos r).ne'⟩,D,E,W⟩
end Torus.High
