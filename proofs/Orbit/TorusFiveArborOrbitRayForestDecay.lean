import TorusFiveArborOrbitRayForestSteps
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

def gap (h b:ℕ):ℚ:=1-(b:ℚ)/h

theorem gap_nonneg (L:b≤h) (P:0<h):0≤gap h b:=by
  have U:0<(h:ℚ):=by exact_mod_cast P
  exact sub_nonneg.mpr ((div_le_one U).mpr (by exact_mod_cast L))

theorem gap_small (h b:ℕ):gap h b≤1:=sub_le_self _ (by positivity)

theorem half (P:0<h) (L:b≤h) (W:h≤a*b):(gap h b)^a≤1/2:=by
  have H:0<(h:ℚ):=by exact_mod_cast P
  let x:ℚ:=(b:ℚ)/h
  have X:0≤x:=by unfold x;positivity
  have E:1≤a*x:=by
    unfold x
    rw [←mul_div_assoc]
    exact (one_le_div H).mpr (by exact_mod_cast W)
  have D:2≤(1+x)^a:=by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith:-2≤x) a)
    linarith
  have G:=gap_nonneg L P
  have K:(gap h b)*(1+x)≤1:=by
    change (1-x)*(1+x)≤1
    nlinarith only [sq_nonneg x]
  have C:=pow_le_pow_left₀ (mul_nonneg G (show 0≤1+x by positivity)) K a
  rw [mul_pow,one_pow] at C
  linarith only [C,mul_le_mul_of_nonneg_left D (pow_nonneg G a)]

theorem decay {s:ℕ} (P:0<h) (L:b≤h) (W:h≤a*b) (E:k≤s*m):
    (gap h b^m)^(a*s)≤1/(2:ℚ)^k:=by
  rw [←pow_mul,show m*(a*s)=a*(s*m) by ring,pow_mul]
  have V:=pow_le_pow_left₀ (pow_nonneg (gap_nonneg L P) a) (half P L W) (s*m)
  rw [div_pow,one_pow] at V
  exact V.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) E))

end
end Torus.Duplex.Forest
