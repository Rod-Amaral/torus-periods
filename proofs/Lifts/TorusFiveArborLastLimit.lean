import TorusFiveArborLastRatio
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

omit [Fact p.Prime] in
theorem total_step (p c:ℕ):total p (c+1)=c+3+p*total p c:=by
  rw [total,total,sum_range_succ',mul_sum,add_comm]
  congr 1
  · simp
  apply sum_congr rfl
  intro i _
  rw [pow_succ',Nat.succ_sub_succ_eq_sub,mul_assoc]

omit [Fact p.Prime] in
theorem total_bound (P:3≤p) (c:ℕ):total p c+(c+2)≤4*p^c:=by
  induction c with
  | zero=>simp [total]
  | succ c ih=>
    rw [total_step,pow_succ']
    have K:=Nat.mul_le_mul_left p ih
    nlinarith

theorem limit (P:3≤p) (H:Feasible p (m+1) (m+1+(c+t)+1) z) (L:S⊆range (p^(m+1)))
    (G:Rows p m S) (K:Together p t z S) (A:∀x∈S,DeepPair p m t z x)
    (Q:p^m≤b*S.card):
    p+(m+1)*(p-1)<4*b*p^(c+3):=by
  have B:=pressure H L G K A
  have V:=total_bound P c
  have Y:0<p^m:=Nat.pow_pos (prime p).pos
  have W:0<b:=by by_contra! R;rw [show b=0 by omega,zero_mul] at Q;omega
  apply Nat.lt_of_mul_lt_mul_right (a:=p^m)
  calc
    _ ≤ (p+(m+1)*(p-1))*(b*S.card):=Nat.mul_le_mul_left _ Q
    _ = b*((p+(m+1)*(p-1))*S.card):=by ring
    _ ≤ b*(total p c * (p*(p*p^(m+1)))):=Nat.mul_le_mul_left _ B
    _ < b*(4*p^c * (p*(p*p^(m+1)))):=by
      have U:total p c<4*p^c:=by omega
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right U (by positivity)) W
    _ = _:=by rw [pow_add,pow_succ];ring

end Last

end Torus.Chain.Canopy
