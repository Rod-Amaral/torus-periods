import TorusFiveArborOrbitRayOrbitCanonical
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


def gap_free (r x u v:ℕ):Prop :=
  ∀z∈(guard r).divisors,Labels r (seed r x*z) u → Labels r (seed r x*z) v

theorem upper_from_gap (Q:q.Prime) (A:0<a) (P:p.Prime) (R:2≤r)
    (qr:(r*p).Coprime q) (pr:r.Coprime p)
    (large:2*(r*q^a)<p) (count:2*r≤q^(k+1))
    (X:2≤x) (V:p+1≤64*x) (wide:129*(d+8*r)+257≤p) (Y:x≤p+1-d)
    (low:r*(p+1)≤q^(k+1)+d+1)
    (cnt:u+v=p+1) (budget:u*r+v≤q^(k+1)) (F:gap_free r x (p+1-d) (u+v*q^a)):
    (exactFormula (r*q^a*p)).factorization q≤target q a k:=by
  apply (stage Q A P (by omega) qr pr large count).mpr
  intro s N D Z G
  obtain ⟨z,U,L,_,W⟩:=compressed R P X V wide Y N D (by omega)
  have C:=Z.of_dvd_left (Nat.mul_dvd_mul_left (r*p) L)
  have B:=D.of_dvd_left (Nat.mul_dvd_mul_left r L)
  have T:=Nat.pos_of_dvd_of_pos L N
  have E:=Mix.plane_mix P (by omega) (by omega:0<r) T A Q C B cnt (F z U W) budget
    ((power_full_iff Q A).mpr le_rfl)
  have M:1<r*p*q^a:=(Nat.one_lt_pow A.ne' Q.one_lt).trans_le
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) P.pos))
  have J:=mono_height M (Nat.mul_pos (Nat.mul_pos T P.pos) (Nat.pow_pos Q.pos))
    (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right L p) (q^(target q a k)))
  rw [mul_right_comm r (q^a)]
  exact (Nat.mul_le_mul_left _ (plane_bound P (by omega) N D (by omega))).trans (E.ge.trans J)
end Torus.High
