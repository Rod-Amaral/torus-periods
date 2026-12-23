import TorusFiveBandRange
import Mathlib.NumberTheory.LSeries.WeakPNT
namespace Torus.Duplex.Density
open Finset
variable {a b d m n k p q t j r l X Y C:ℕ}

open Filter Chebyshev Real
open scoped Topology

theorem upper :
    Tendsto (fun x:ℝ => (Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1) := by
  have H := tendsto_theta_div_atTop.add
    isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero
  rw [add_zero] at H
  refine H.congr fun x => ?_
  simp only [id_eq,←add_div,add_sub_cancel]

theorem thresholds :
    ∃ M:ℕ, 1≤M ∧ ∀ x:ℝ,(M:ℝ)≤x →
      999*x ≤ 1000*theta x ∧ 1000*theta x≤1001*x ∧
      100*(Nat.primeCounting ⌊x⌋₊:ℝ)*log x ≤ 101*x := by
  have E : ∀ᶠ x:ℝ in atTop, 999*x ≤ 1000*theta x ∧ 1000*theta x≤1001*x ∧
      100*(Nat.primeCounting ⌊x⌋₊:ℝ)*log x ≤ 101*x := by
    filter_upwards [tendsto_theta_div_atTop.eventually_const_lt (show (999:ℝ)/1000<1 by norm_num),
      tendsto_theta_div_atTop.eventually_lt_const (show (1:ℝ)<1001/1000 by norm_num),
      upper.eventually_lt_const (show (1:ℝ)<101/100 by norm_num),eventually_gt_atTop 0]
      with x lo hi count pos
    have H := (lt_div_iff₀ pos).mp lo
    have L := (div_lt_iff₀ pos).mp hi
    have C := (div_lt_iff₀ pos).mp count
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨m,h⟩ := eventually_atTop.mp E
  obtain ⟨n,l⟩ := exists_nat_gt m
  exact ⟨n+1,by omega,fun x u => h _ (le_trans l.le (by push_cast at u;linarith))⟩

theorem bound_weight {y z:ℝ} (pos:0≤y) (le:y≤z) (top:z≤X)
    (S:Finset ℕ) (inc:∀p:ℕ,p.Prime → y<p → (p:ℝ)≤z → p∈S) :
    theta z - theta y ≤ S.card*log X := by
  have h := Nat.primesLE_mono (Nat.floor_mono le)
  rw [theta_eq_sum_primesLE,theta_eq_sum_primesLE,←sum_sdiff h,add_sub_cancel_right]
  let T := Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊y⌋₊
  have step (p) (hp:p∈T) : p∈S ∧ log p ≤ log X := by
    obtain ⟨w,e⟩ := mem_sdiff.mp hp
    obtain ⟨g,f⟩ := Nat.mem_primesLE.mp w
    have L := (Nat.le_floor_iff (pos.trans le)).mp g
    have Y : y<(p:ℝ) := lt_of_not_ge (fun u => e (Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff pos).mpr u,f⟩))
    exact ⟨inc _ f Y L, Real.log_le_log (by exact_mod_cast f.pos) (L.trans top)⟩
  have sub : T⊆S := fun p hp => (step p hp).1
  by_cases g : X=0
  · simp [g] at top
    have eq : z=y := by linarith
    have H : T=∅ := by simp [T,eq]
    change ∑ p∈T, log (p:ℝ) ≤ _
    simp [H,g]
  calc
    _ ≤ ∑ _p∈T, log (X:ℝ) := sum_le_sum (fun p h => (step p h).2)
    _ = T.card*log X := by rw [sum_const,nsmul_eq_mul]
    _ ≤ S.card*log X := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub)
      (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr g))

#print axioms thresholds
#print axioms bound_weight
end Torus.Duplex.Density
