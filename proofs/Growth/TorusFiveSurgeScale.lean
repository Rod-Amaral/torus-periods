import TorusFiveSurgeIndex
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

open Filter Real
open scoped Topology

variable {M R:ℕ→ℕ}

theorem scale_eq (t:ℕ) :
    log (log (scaleTop t:ℝ))=t*log 32+log (log 2):=by
  simp only [scaleTop,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  rw [log_mul (by positivity) (log_pos (by norm_num: (1:ℝ)<2)).ne',log_pow]

theorem index_scale (hm:Tendsto M atTop atTop) :
    Tendsto (fun i=>log (log (M i:ℝ))/(heightIndex (M i):ℝ)) atTop (𝓝 (log 32)):=by
  have large:Tendsto (fun i=> (heightIndex (M i):ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp (large_index hm)
  have both (c:ℝ) : Tendsto (fun i=>log 32+c/(heightIndex (M i):ℝ)) atTop (𝓝 (log 32)):=by
    simpa using (tendsto_const_nhds (x:=log 32) (f:=atTop (α:=ℕ))).add
      ((tendsto_const_nhds (x:=c)).div_atTop large)
  have wr (i:ℕ) (g:1<M i) (h:0<(heightIndex (M i):ℝ)) :
      log 32+log (log 2)/(heightIndex (M i):ℝ) ≤ log (log (M i:ℝ))/(heightIndex (M i):ℝ) ∧
      log (log (M i:ℝ))/(heightIndex (M i):ℝ) ≤ log 32+(log 32+log (log 2))/(heightIndex (M i):ℝ):=by
    let T:=heightIndex (M i)
    obtain ⟨l,u⟩:=index_bounds g
    have d:1<(scaleTop T:ℝ):=by
      exact_mod_cast (one_lt_pow₀ (by decide:1<(2:ℕ)) (by positivity:(32:ℕ)^T≠0))
    have L:=log_le_log (log_pos d) (log_le_log (by linarith:0<(scaleTop T:ℝ))
      (show (scaleTop T:ℝ)≤M i by exact_mod_cast l))
    have j:1<(M i:ℝ):=by exact_mod_cast g
    have U:=log_le_log (log_pos j) (log_le_log (by linarith:0<(M i:ℝ))
      (show (M i:ℝ)≤scaleTop (T+1) by exact_mod_cast u.le))
    rw [scale_eq] at L U
    rw [Nat.cast_add,Nat.cast_one] at U
    change 0<(T:ℝ) at h
    change log 32+log (log 2)/(T:ℝ) ≤ log (log (M i:ℝ))/(T:ℝ) ∧
      log (log (M i:ℝ))/(T:ℝ) ≤ log 32+(log 32+log (log 2))/(T:ℝ)
    constructor <;> field_simp <;> linarith only [L,U]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (both (log (log 2))) (both (log 32+log (log 2)))
  · filter_upwards [hm.eventually (eventually_gt_atTop 1),large.eventually (eventually_gt_atTop 0)]
      with i g h using (wr i g h).1
  filter_upwards [hm.eventually (eventually_gt_atTop 1),large.eventually (eventually_gt_atTop 0)]
    with i g h using (wr i g h).2

end Torus.Distribution.Surge
