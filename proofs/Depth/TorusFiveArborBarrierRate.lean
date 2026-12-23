import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy

variable {U:Finset ℕ}
theorem moving_share (O:2<p) (H:Feasible p (t+1+(a+1)) (2*(t+1+(a+1))+c) z)
    (P:Prefix p (t+1+(a+1)) t z) (R:U⊆range (p^t))
    (V:∀u∈U,splitAt p (t+1+(a+1)) t z u):
    (p+(t+1)*(p-1))*U.card ≤ p^2*expense p c*p^t:=by
  apply le_trans _ (price_count O H P)
  apply Nat.mul_le_mul_left
  rw [show t+1+(a+1)=a+t+2 by omega] at H P V ⊢
  exact charge_splits O H P R V

theorem moving_cost (O:2<p) (H:Feasible p (t+1+(a+1)) (2*(t+1+(a+1))+c) z)
    (P:Prefix p (t+1+(a+1)) t z) (R:U⊆range (p^t))
    (V:∀u∈U,splitAt p (t+1+(a+1)) t z u) (M:p^t≤b*U.card):
    p+(t+1)*(p-1) ≤ b*(p^2*expense p c):=by
  have E:=moving_share O H P R V
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (prime p).pos (n:=t))
  apply (Nat.mul_le_mul_left _ M).trans
  rw [mul_left_comm,mul_assoc b]
  exact Nat.mul_le_mul_left _ E

theorem moving_power (O:2<p) (H:Feasible p (t+1+(a+1)) (2*(t+1+(a+1))+c) z)
    (P:Prefix p (t+1+(a+1)) t z) (R:U⊆range (p^t))
    (V:∀u∈U,splitAt p (t+1+(a+1)) t z u) (M:p^t≤b*U.card):
    (p-1)*(p+(t+1)*(p-1)) < b*p^2*(p+3)*p^(c+1):=by
  have E:=moving_cost O H P R V M
  have Q:=expense_eq (prime p).pos c
  rw [mul_add] at Q
  have Z:0<b:=Nat.pos_of_mul_pos_right ((Nat.pow_pos (prime p).pos).trans_le M)
  apply (Nat.mul_le_mul_left (p-1) E).trans_lt
  rw [←mul_assoc b, mul_left_comm, mul_assoc (b*p^2)]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos Z (Nat.pow_pos (prime p).pos))

theorem tight_share (O:2<p) (H:Feasible p (t+1+(a+1)) (2*(t+1+(a+1))+c) z)
    (Q:2*(a+1)+c≤heightIndex p (a+1))
    (P:Prefix p (t+1+(a+1)) t z) (R:U⊆range (p^t))
    (V:∀u∈U,splitAt p (t+1+(a+1)) t z u):
    (p+(t+1)*(p-1))*U.card ≤ p^2*(p+2+c*(p-1))*p^t:=by
  let W := eligible p t (t+1+(a+1)) z
  have B : W ⊆ range (p^(t+1)) := filter_subset _ _
  have K : Torus.Chain.Canopy.Together p t z W := by
    intro x X y Y
    have L := Nat.pow_le_pow_right (prime p).pos
      (show t+1 ≤ t+1+(a+1) by omega)
    exact P _ ((mem_range.mp (B X)).trans_le L) _ ((mem_range.mp (B Y)).trans_le L)
  have A := tight O H Q B (fun _ X => (mem_filter.mp X).2) K (by omega)
  rw [Nat.add_sub_cancel_left,pow_one,pow_succ] at A
  apply le_trans _ (A.trans (le_of_eq (by ring)))
  apply Nat.mul_le_mul_left
  unfold W
  rw [show t+1+(a+1)=a+t+2 by omega] at H P V ⊢
  exact charge_splits O H P R V

theorem three_share (H:Feasible 3 (t+1+(a+1)) (2*(t+1+(a+1))+2) z)
    (Q:4≤a+1) (P:Prefix 3 (t+1+(a+1)) t z) (R:U⊆range (3^t))
    (V:∀u∈U,splitAt 3 (t+1+(a+1)) t z u):
    (2*t+5)*U.card≤81*3^t:=by
  have J:=tight_share (by decide) H (Torus.Pencil.Fuse.Arbor.ternaryLower Q) P R V
  rw [show 3+(t+1)*(3-1)=2*t+5 by omega] at J
  exact J
end Torus.Pencil.Arbor.Depth
