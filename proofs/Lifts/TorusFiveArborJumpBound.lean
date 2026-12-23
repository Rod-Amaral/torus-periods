import TorusFiveArborJumpSplit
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

theorem tail (O:2<p) (H:Feasible p (m+1) (m+1+(b+1)) z)
    (F:Funds p m b q z):Tail p m q z:=by
  induction m generalizing z b q with
  | zero=>exact leaf (F.pos O H)
  | succ m ih=>
    induction b generalizing z with
    | zero=>have:=H.level_one O;omega
    | succ b inner=>
      by_cases V:Quiet p (m+2) z
      · have W:=inner (H.cut V) (F.cut H.lip V)
        intro k
        rw [many_cut H.lip V]
        exact W _
      have P:=F.pos O H
      rw [show m+1+1+(b+1+1)=m+1+(b+1+1)+1 by omega] at H
      have Y (i:ZMod p) (s:ℕ) (D:Funds p m (b+1) s (child z i)):Tail p m s (child z i):=
        ih (H.restrict i) D
      by_cases A:Active (root p z)
      · exact Tail.moving H O V A F P Y
      exact Tail.flat H V A F P Y

theorem distribution (O:2<p) (H:Feasible p (m+1) (2*(m+1)+C) z) (k:ℕ):
    p^k*many p m z k≤p^(m+1)*trials p (C*(p-1)+1) k:=by
  rw [show 2*(m+1)+C=m+1+(m+C+1) by omega] at H
  exact tail O H (funds H) k

omit [Fact p.Prime] in
theorem no_budget (p k:ℕ):trials p 0 k=0:=by
  induction k with
  | zero=>simp [trials]
  | succ k W=>simp [trials,W]

omit [Fact p.Prime] in
theorem one_budget (p k:ℕ):trials p 1 k=1:=by
  induction k with
  | zero=>simp [trials]
  | succ k W=>simp [trials,W,no_budget]

omit [Fact p.Prime] in
theorem exponential (O:2<p) (q k:ℕ):
    2^k*trials p (q+1) k≤p^k*4^q:=by
  induction k generalizing q with
  | zero=>
    simp only [trials,pow_zero,one_mul,ite_eq_left (Nat.succ_pos q)]
    exact Nat.succ_le_of_lt (by positivity)
  | succ k ih=>
    cases q with
    | zero=>
      rw [zero_add,one_budget,pow_zero,mul_one,mul_one]
      exact Nat.pow_le_pow_left O.le _
    | succ q=>
      rw [trials,Nat.add_sub_cancel,pow_succ',mul_assoc,mul_add,mul_left_comm (2^k) (p-1)]
      apply (Nat.mul_le_mul_left 2 (Nat.add_le_add (ih (q+1)) (Nat.mul_le_mul_left (p-1) (ih q)))).trans
      rw [pow_succ' 4,pow_succ' p]
      nlinarith [Nat.mul_le_mul_right (p^k*4^q) (show 2*(4+(p-1))≤4*p by omega)]

theorem rare (O:2<p) (H:Feasible p (m+1) (2*(m+1)+C) z) (k:ℕ):
    2^k*many p m z k≤p^(m+1)*4^(C*(p-1)):=by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (prime p).pos (n:=k))
  rw [mul_left_comm (p^k) (2^k)]
  apply (Nat.mul_le_mul_left _ (distribution O H k)).trans
  rw [mul_left_comm (2^k),mul_left_comm (p^k)]
  exact Nat.mul_le_mul_left _ (exponential O _ _)

end Jump

end Torus.Chain.Canopy
