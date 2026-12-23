import TorusFiveArborOrbitRayOrbit
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem guard_high (_R:2≤r) (X:2≤x) (V:p+1≤64*x):
    hi r p∣p^2*(seed r x*guard r):=by
  rw [hi,seed,guard,←prod_mul_distrib]
  apply mul_dvd_mul_left
  apply prod_dvd_prod_of_dvd
  intro l L
  have Q:=(Nat.mem_primeFactors.mp L).1
  have H:ordCompl[l] r * (p+1)≤(64*r)*x:=by
    have :=Nat.mul_le_mul (Nat.div_le_self r (ordProj[l] r)) V
    rw [mul_left_comm r 64,←mul_assoc] at this
    exact this
  have B:Nat.clog l (ordCompl[l] r * (p+1))≤Nat.clog l x+Nat.clog l (64*r):=by
    apply (Nat.clog_le_iff_le_pow Q.one_lt).mpr
    rw [pow_add,mul_comm (l^Nat.clog l x)]
    exact H.trans (Nat.mul_le_mul (Nat.le_pow_clog Q.one_lt _) (Nat.le_pow_clog Q.one_lt _))
  have :=Nat.clog_pos Q.one_lt X
  rw [←pow_add]
  exact pow_dvd_pow _ (by omega)

theorem guarded (R:2≤r) (P:p.Prime) (X:2≤x) (V:p+1≤64*x)
    (wide:129*(d+8*r)+257≤p):
    IsPeriod (r*p) (p^2*(seed r x*guard r)):=by
  have M:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (show 0<r by omega))
  apply (setPeriod_iff M).mp
  apply (period_iff_formula_dvd M).mpr
  refine ⟨Nat.mul_pos (Nat.pow_pos P.pos) (Nat.mul_pos (seed_pos ..) (guard_pos ..)),?_⟩
  apply dvd_trans _ (guard_high R X V)
  refine (sandwich (by omega:0<r) P (by omega) ?_).2
  intro l L
  have :=Nat.le_of_dvd (show 0<r by omega) (Nat.mem_primeFactors.mp L).2.1
  exact Or.inr (by omega)
end Torus.High
