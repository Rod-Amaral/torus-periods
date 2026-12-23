import TorusFiveSurgeScale
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

open Filter Real
open scoped Topology

variable {M R:ℕ→ℕ}

theorem logs_grow (hm:Tendsto M atTop atTop) :
    Tendsto (fun i=>log (log (M i:ℝ))) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))

theorem gain_of (hm:Tendsto M atTop atTop)
    (gain:Tendsto (fun i=>(R i:ℝ)/log (log (M i:ℝ))) atTop atTop) (c:ℕ) :
    ∀ᶠ i in atTop,c*heightIndex (M i)≤R i:=by
  have g:=gain.atTop_mul_pos (log_pos (by norm_num: (1:ℝ)<32)) (index_scale hm)
  filter_upwards [g.eventually (eventually_ge_atTop (c:ℝ)),(logs_grow hm).eventually
    (eventually_gt_atTop 0),(large_index hm).eventually (eventually_gt_atTop 0)] with i h f pos
  have w:0<(heightIndex (M i):ℝ):=by exact_mod_cast pos
  change (c:ℝ)≤(R i:ℝ)/log (log (M i:ℝ))*(log (log (M i:ℝ))/(heightIndex (M i):ℝ)) at h
  rw [div_mul_div_cancel₀ f.ne'] at h
  exact_mod_cast (le_div_iff₀ w).mp h

theorem size_of (hm:Tendsto M atTop atTop)
    (gain:Tendsto (fun i=>(R i:ℝ)/log (log (M i:ℝ))) atTop atTop)
    (size:Tendsto (fun i=>(R i:ℝ)*log (R i:ℝ)/log (M i:ℝ)) atTop (𝓝 0)) (c:ℕ) :
    ∀ᶠ i in atTop,(32*R i)^(c*R i)≤M i:=by
  have h:=((tendsto_const_nhds (x:=(2:ℝ)*c)).mul size)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num: (0:ℝ)<1)),
    (large_index hm).eventually (eventually_ge_atTop 32),gain_of hm gain 1,
    hm.eventually (eventually_gt_atTop 1)] with i w hi g hn
  have n:1<(M i:ℝ):=by exact_mod_cast hn
  have y:32≤(R i:ℝ):=by exact_mod_cast (show 32≤R i by omega)
  have f:0<(R i:ℝ):=by linarith
  have u:0<(M i:ℝ):=by linarith
  change 2*(c:ℝ)*((R i:ℝ)*log (R i:ℝ)/log (M i:ℝ))<1 at w
  rw [←mul_div_assoc,div_lt_one (log_pos n)] at w
  have g':log 32≤log (R i:ℝ):=log_le_log (by norm_num) y
  have e:log ((32*(R i:ℝ))^(c*R i)) ≤ log (M i:ℝ):=by
    rw [log_pow,log_mul (by norm_num) (by positivity),Nat.cast_mul]
    linarith only [w,mul_le_mul_of_nonneg_left g' (by positivity:0≤(c:ℝ)*R i)]
  exact_mod_cast (log_le_log_iff (by positivity) u).mp e

end Torus.Distribution.Surge
