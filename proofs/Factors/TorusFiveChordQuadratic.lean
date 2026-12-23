import TorusFiveChordRadical
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

def quadratic (u v:F) : P := (X+C u)^2+C v

theorem quad_monic (u v:F) : (quadratic u v).Monic := by
  apply ((monic_X_add_C u).pow 2).add_of_left
  apply degree_lt_degree
  rw [natDegree_C,natDegree_pow,natDegree_X_add_C]
  decide

theorem quad_degree (u v:F) : (quadratic u v).natDegree=2 := by
  rw [quadratic,natDegree_add_eq_left_of_natDegree_lt,natDegree_pow,natDegree_X_add_C]
  rw [natDegree_C,natDegree_pow,natDegree_X_add_C];decide

theorem two_ne (hp:2<p) : (2:F)≠0 := by
  have g : (↑(2:ℕ):F)≠0:=fun v=>hp.not_ge
    (Nat.le_of_dvd (by decide:0<2) ((ZMod.natCast_eq_zero_iff _ _).mp v))
  simpa only [Nat.cast_ofNat] using g

theorem quad_free (hp:2<p) (u v:F) (ne:v≠0) : Squarefree (quadratic u v) := by
  apply Separable.squarefree
  refine ⟨C v⁻¹,-(C v⁻¹*C (2:F)⁻¹*(X+C u)),?_⟩
  rw [quadratic,derivative_add,derivative_C,add_zero,derivative_sq,derivative_add,
    derivative_X,derivative_C,add_zero,mul_one]
  have h : C v⁻¹ * C v=(1:P):=by rw [←map_mul,inv_mul_cancel₀ ne,map_one]
  have w : C (2:F)⁻¹*C (2:F)=(1:P):=by rw [←map_mul,inv_mul_cancel₀ (two_ne hp),map_one]
  linear_combination h - C v⁻¹*(X+C u)^2*w

theorem nonsquare (hp:2<p) (odd:2*m+1=p) {x:F} (h:¬IsSquare x) : x^m = -1 := by
  have ne:x≠0:=fun e=>h ⟨0,by simp [e]⟩
  have j := FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n];omega:ringChar F≠2) ne
  rw [ZMod.card,show p/2=m by omega] at j
  have e : (x^m)^2=1:=by rw [←pow_mul,show m*2=p-1 by omega,ZMod.pow_card_sub_one_eq_one ne]
  exact (sq_eq_one_iff.mp e).resolve_left (mt j.mpr h)

#print axioms quad_free
#print axioms nonsquare
end
end Torus.Chord
