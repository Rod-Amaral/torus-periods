import TorusFiveArborJumpMean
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

theorem Mean.combine (O:2<p) (H:Feasible p (m+2) (m+1+(b+1)+1) z)
    (F:Funds p (m+1) b q z) (V:¬Quiet p (m+2) z)
    (Y:∀i:ZMod p,∀s,Funds p m b s (child z i) → Mean p m s (child z i)):
    Mean p (m+1) q z:=by
  have B:=sum_le_sum (s:=univ) (fun i _=>one_child O (H.restrict i) H.lip F (Y i))
  rw [sum_add_distrib,←mul_sum,←sum_mul,←card_filter,
    sum_const,card_univ,ZMod.card,smul_eq_mul] at B
  have R:=Nat.mul_le_mul_right (p^(m+1)) (rate H O V b)
  rw [mul_comm p (charged p m b z).card,mul_assoc (charged p m b z).card] at R
  rw [Mean,split_total,mul_add,←mul_assoc,add_comm]
  apply (Nat.add_le_add_left R _).trans
  apply B.trans
  rw [pow_succ' _ (m+1)]
  exact le_of_eq (by ring)

theorem mean (O:2<p) (H:Feasible p (m+1) (m+1+(b+1)) z)
    (F:Funds p m b q z):Mean p m q z:=by
  induction m generalizing z b q with
  | zero=>simp [Mean,total,steps]
  | succ m ih=>
    induction b generalizing z with
    | zero=>have:=H.level_one O;omega
    | succ b inner=>
      by_cases V:Quiet p (m+2) z
      · have W:=inner (H.cut V) (F.cut H.lip V)
        simpa only [Mean,total,same_cut H.lip V] using W
      rw [show m+1+1+(b+1+1)=m+1+(b+1+1)+1 by omega] at H
      exact Mean.combine O H F V (fun i _ D=>ih (H.restrict i) D)

theorem average (O:2<p) (H:Feasible p (m+1) (2*(m+1)+C) z):
    total p m z≤p*C*p^(m+1):=by
  rw [show 2*(m+1)+C=m+1+(m+C+1) by omega] at H
  have B:=mean O H (funds H)
  rw [Mean,Nat.add_sub_cancel] at B
  apply Nat.le_of_mul_le_mul_left _ (show 0<p-1 by omega)
  apply B.trans
  exact le_of_eq (by ring)

end Jump

end Torus.Chain.Canopy
