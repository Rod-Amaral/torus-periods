import TorusFiveChordEstimate
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

theorem scale_cancel {c:F} (ne:c≠0) {U V:P} (h:U ∣ C c*V) : U ∣ V := by
  convert dvd_mul_of_dvd_right h (C c⁻¹) using 1
  rw [←mul_assoc,←map_mul,inv_mul_cancel₀ ne,map_one,one_mul]

theorem obstruction {Q R:P} (q:Q.Monic) (r:R.Monic) (s:Squarefree Q)
    (deg:R.natDegree≤Q.natDegree) (diff:R≠Q) : Oblique (Q*R) := by
  intro U V c e
  by_contra nu
  have nc:c≠0:=by
    intro z
    rw [z,map_zero,zero_mul] at e
    exact mul_ne_zero (mul_ne_zero q.ne_zero r.ne_zero) (pow_ne_zero _ nu) e
  have d:U^2∣V^2:=scale_cancel nc (e ▸ dvd_mul_left _ _ : U^2∣C c*V^2)
  obtain ⟨W,rfl⟩:U∣V:=(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp d
  have f:Q*R=C c*W^2:=by
    apply mul_right_cancel₀ (pow_ne_zero 2 nu)
    rw [e,mul_pow];ring
  have g:Q∣W^2:=scale_cancel nc (f ▸ dvd_mul_right _ _ : Q∣C c*W^2)
  obtain ⟨T,rfl⟩:Q∣W:=(s.dvd_pow_iff_dvd (by decide:2≠0)).mp g
  apply diff
  apply eq_of_monic_of_dvd_of_natDegree_le q r _ deg
  refine ⟨C c*T^2,?_⟩
  apply mul_left_cancel₀ q.ne_zero
  rw [f];ring

#print axioms obstruction
end
end Torus.Chord
