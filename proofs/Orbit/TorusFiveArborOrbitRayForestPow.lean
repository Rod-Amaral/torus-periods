import TorusFiveArborOrbitRayForestJoint
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

def steps (A:ℕ):ℕ:=A*2^(4*(A+1))

theorem partition (B:0<b) (H:2*b≤h):
    h-1≤h/(2*b)*(4*b) ∧ h/(2*b)*(2*b)≤h:=by
  let t:=h/(2*b)
  have L:0<t:=Nat.div_pos H (by omega)
  have P:h<(t+1)*(2*b):=(Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  have E:=(Nat.mul_le_mul_right (2*b) (show t+1≤2*t by omega))
  refine ⟨le_trans (Nat.sub_le _ _) (P.le.trans (E.trans_eq ?_)),Nat.div_mul_le_self _ _⟩
  unfold t
  ring

theorem block (B:0<b) (H:2*b≤h):
    1/(2:ℚ)≤(1-(b:ℚ)/h)^(h/(2*b)):=by
  have P:0<(h:ℚ):=by exact_mod_cast (show 0<h by omega)
  have J:(b:ℚ)≤h:=by exact_mod_cast (show b≤h by omega)
  have V:-2≤ -((b:ℚ)/h):=by
    have :=(div_le_one P).mpr J
    linarith
  have U:=one_add_mul_le_pow V (h/(2*b))
  rw [←sub_eq_add_neg] at U
  have E:((h/(2*b):ℕ):ℚ)*(2*b)≤h:=by exact_mod_cast (partition B H).2
  apply le_trans _ U
  field_simp
  nlinarith only [E]

theorem power_lower (B:0<b) (H:2*b≤h) {x:ℚ} (E:1-(b:ℚ)/h≤x):
    1/(2:ℚ)^(4*b)≤x^(h-1):=by
  have P:0<(h:ℚ):=by exact_mod_cast (show 0<h by omega)
  have J:(b:ℚ)≤h:=by exact_mod_cast (show b≤h by omega)
  have C:0≤1-(b:ℚ)/h:=sub_nonneg.mpr ((div_le_one P).mpr J)
  have D:1-(b:ℚ)/h≤1:=sub_le_self _ (by positivity)
  have V:=pow_le_pow_left₀ (by norm_num:0≤(1:ℚ)/2) (block B H) (4*b)
  rw [div_pow,one_pow,←pow_mul] at V
  exact V.trans ((pow_le_pow_of_le_one C D (partition B H).1).trans
    (pow_le_pow_left₀ C E _))

end
end Torus.Duplex.Forest
