import TorusFiveSurgeGrowth
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

open Filter Real
open scoped Topology

variable {M R:ℕ→ℕ}

theorem rescale (x r z t:ℝ) (tz:0<t) (zp:0<z) (more:1<r/z) :
    x/(r*log (r/t)) * (1+log (z/t)/log (r/z))=x/(r*log (r/z)) ∨ r=t:=by
  by_cases a:r=t
  · exact Or.inr a
  left
  have pos:0<r:=(div_pos_iff_of_pos_right zp).mp (by linarith:0<r/z)
  have f:log (r/t)≠0:=by
    rcases lt_or_gt_of_ne a with h|h
    · exact (log_neg (by positivity) ((div_lt_one tz).mpr h)).ne
    exact (log_pos ((one_lt_div tz).mpr h)).ne'
  have k:log (r/t)=log (r/z)+log (z/t):=by
    rw [←log_mul (by positivity) (by positivity),div_mul_div_cancel₀ zp.ne']
  have nz:0<log (r/z):=log_pos more
  field_simp
  linear_combination -x*k

theorem limit (hm:Tendsto M atTop atTop)
    (gain:Tendsto (fun i=>(R i:ℝ)/log (log (M i:ℝ))) atTop atTop)
    (size:Tendsto (fun i=>(R i:ℝ)*log (R i:ℝ)/log (M i:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i=>log ((M i:ℝ)/(rareSet (M i) (R i)).card) /
      ((R i:ℝ)*log ((R i:ℝ)/log (log (M i:ℝ))))) atTop (𝓝 1):=by
  have law:=index_limit hm (gain_of hm gain) (size_of hm gain size)
  have c:=((index_scale hm).log (log_pos (by norm_num: (1:ℝ)<32)).ne').div_atTop
    (tendsto_log_atTop.comp gain)
  have d:=law.mul ((tendsto_const_nhds (x:=(1:ℝ))).add c)
  rw [add_zero,mul_one] at d
  apply d.congr'
  filter_upwards [(large_index hm).eventually (eventually_gt_atTop 0),
    (logs_grow hm).eventually (eventually_gt_atTop 0), gain.eventually (eventually_gt_atTop 1),
    gain_of hm gain 2] with i t z r g
  have tl:(heightIndex (M i):ℝ)<(R i:ℝ):=by exact_mod_cast (show heightIndex (M i)<R i by omega)
  exact (rescale (log ((M i:ℝ)/(rareSet (M i) (R i)).card)) (R i) _ (heightIndex (M i))
    (by exact_mod_cast t) z r).resolve_right tl.ne'

#print axioms limit

end Torus.Distribution.Surge
