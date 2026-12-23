import TorusFiveSurgeLog
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

open Filter Real
open scoped Topology

theorem large_index {M:ℕ→ℕ} (hm:Tendsto M atTop atTop) :
    Tendsto (fun i=>heightIndex (M i)) atTop atTop:=by
  refine tendsto_atTop.2 fun t=>?_
  filter_upwards [hm.eventually (eventually_ge_atTop (scaleTop t))] with i hi
  exact index_le hi

theorem index_limit {M R:ℕ→ℕ} (hm:Tendsto M atTop atTop)
    (gain:∀c:ℕ,∀ᶠ i in atTop,c*heightIndex (M i)≤R i)
    (space:∀c:ℕ,∀ᶠ i in atTop,(32*R i)^(c*R i)≤M i) :
    Tendsto (fun i=>rateRatio (M i) (R i)) atTop (𝓝 1):=by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε pos
  obtain ⟨s,lt⟩:=exists_nat_gt (3/ε+2)
  have f:0<3/ε:=by positivity
  have s2:2≤s:=by exact_mod_cast (show (2:ℝ)≤s by linarith)
  have sp:0<s:=by omega
  have err : 3/(s:ℝ)<ε:=(div_lt_iff₀ (by positivity)).mpr
    (by have g:=(div_lt_iff₀ pos).mp (show 3/ε<(s:ℝ) by linarith)
        rw [mul_comm];exact g)
  filter_upwards [hm.eventually (eventually_gt_atTop 1),
    (large_index hm).eventually (eventually_ge_atTop (64*(s+3)^2)),
    (large_index hm).eventually (eventually_gt_atTop 0),
    gain 2,gain (2^(30*s)),space (256*s)] with i n t u g a b
  have pin:=rate_law s2 t a b n
  rw [Real.dist_eq]
  exact (error s2 u (by omega) (by omega) pin).trans_lt err

#print axioms index_limit

end Torus.Distribution.Surge
