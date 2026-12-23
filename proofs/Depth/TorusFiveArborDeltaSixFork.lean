import TorusFiveArborDeltaSixMixed
import TorusFiveArborPairTimes
import TorusFiveArborChainCost
namespace Torus.Pencil.Arbor.Depth.DeltaSix
open Torus.Tree Torus.Pencil.Fuse.Arbor
variable {a b k n q : ℕ} {z : ℕ → ℤ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem low (H:exactFormula 729=4782969) (k:ℕ) :
    heightIndex 3 (6+2*k) ≤ 14+5*k := by
  induction k with
  | zero=>
    obtain ⟨_,B⟩:=criterion729.mp H
    exact (feasible_iff (by decide:0<6) (by decide:6≤14)).mp ⟨_,B⟩
  | succ k ih=>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
    exact (two_step (by omega:0<6+2*k) (by decide:2<3) (by decide)).trans
      (Nat.add_le_add_right ih _)

theorem low_period (H:exactFormula 729=4782969) (k:ℕ) :
    SetPeriod (3^(6+2*k)) (3^(14+5*k)) := by
  have P:0<6+2*k:=by omega
  rw [period_iff_formula_dvd (Nat.one_lt_pow P.ne' (by decide:1<(3:ℕ))),
    power_index (prime 3) P]
  exact ⟨by positivity,pow_dvd_pow _ (low H k)⟩

theorem upper (H:exactFormula 729=14348907) (Z:Feasible 3 5 12 z) (r:ZMod 3) :
    ∃ x<243,0<load 5 6 r z x := by
  by_contra! L
  have E:=(Torus.Chain.shorter729 Z (r:=r) (fun x X=>Nat.eq_zero_of_le_zero (L x X))).1
  exact (by decide:(14348907:ℕ)≠4782969) (H.symm.trans E)

end Torus.Pencil.Arbor.Depth.DeltaSix
