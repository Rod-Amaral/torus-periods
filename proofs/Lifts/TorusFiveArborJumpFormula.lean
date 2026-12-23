import TorusFiveArborJumpBound
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

namespace Jump
open Torus.Chain.Divide Torus.RowGraph
variable {q C h D:ℕ} {I J:ZMod p} {w:ℕ→ℤ}

omit [Fact p.Prime] in
theorem binomial (p q k:ℕ):
    trials p q k=∑i∈range q,k.choose i*(p-1)^i:=by
  induction k generalizing q with
  | zero=>
    cases q with
    | zero=>simp [trials]
    | succ q=>simp [trials,sum_range_succ']
  | succ k ih=>
    cases q with
    | zero=>simp [no_budget]
    | succ q=>
      rw [trials,Nat.add_sub_cancel,ih,ih,sum_range_succ',sum_range_succ' _ q]
      rw [add_right_comm,mul_sum,←sum_add_distrib,Nat.choose_zero_right,Nat.choose_zero_right]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [Nat.choose_succ_succ,pow_succ']
      ring

theorem odds (O:2<p) (H:Feasible p (m+1) (2*(m+1)+C) z) (k:ℕ):
    p^k*many p m z k≤p^(m+1)*(∑i∈range (C*(p-1)+1),k.choose i*(p-1)^i):=by
  rw [←binomial]
  exact distribution O H k

theorem at729 (H:Feasible 3 6 14 z):many 3 5 z 5≤633:=by
  have B:=distribution (m:=5) (C:=2) (by decide:2<3) H 5
  norm_num [trials] at B
  omega

end Jump

end Torus.Chain.Canopy
