import TorusFiveArborJumpWindow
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

variable {G:Finset Window}

noncomputable def passes (p m:ℕ) (z:ℕ→ℤ) (G:Finset Window) (k:ℕ):Finset ℕ:=
  (range (p^(m+1))).filter fun x=>k≤(G.filter (Works p m z x)).card

theorem Windows.passes_le (Q:Windows m G) (O:2<p) (H:Feasible p (m+1) (2*(m+1)+C) z)
    (k:ℕ):p^k*(passes p m z G k).card≤p^(m+1)*trials p (C*(p-1)+1) k:=by
  apply le_trans _ (distribution O H k)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x X
  obtain ⟨B,A⟩:=mem_filter.mp X
  exact mem_filter.mpr ⟨B,A.trans (Q.tally_le H.lip (mem_range.mp B))⟩

theorem full_trial (p k:ℕ) (P:0<p):
    trials p k k+(p-1)^k=p^k:=by
  have E:=add_pow (p-1) 1 k
  rw [Nat.sub_add_cancel P] at E
  conv_rhs=>rw [E,sum_range_succ]
  rw [binomial]
  simp only [one_pow,mul_one,Nat.choose_self]
  simp [mul_comm]

omit [Fact p.Prime] in
theorem trials_down (P:0<p) (S:q≤k):trials p q k+(p-1)^k≤p^k:=by
  apply (Nat.add_le_add_right (trials_le (k:=k) S) _).trans
  exact le_of_eq (full_trial p k P)

theorem Windows.missing (Q:Windows m G) (O:2<p) (H:Feasible p (m+1) (2*(m+1)+C) z)
    (S:C*(p-1)<k):
    p^(m+1)*(p-1)^k≤p^k*(p^(m+1)-(passes p m z G k).card):=by
  have V:=Q.passes_le O H k
  have W:=Nat.mul_le_mul_left (p^(m+1)) (trials_down (q:=C*(p-1)+1) (prime p).pos S)
  rw [mul_add,mul_comm (p^(m+1)) (p^k)] at W
  rw [Nat.mul_sub]
  omega

theorem Windows.all (Q:Windows m G) (O:2<p) (H:Feasible p (m+1) (2*(m+1)+C) z)
    (R:∀x<p^(m+1),k≤(G.filter (Works p m z x)).card):k≤C*(p-1):=by
  by_contra! S
  have E:passes p m z G k=range (p^(m+1)):=filter_true_of_mem (fun _ X=>R _ (mem_range.mp X))
  have V:=Q.missing O H S
  rw [E,card_range,Nat.sub_self,mul_zero] at V
  have Y:0<p-1:=by omega
  exact (by positivity:0<p^(m+1)*(p-1)^k).not_ge V

end Jump

end Torus.Chain.Canopy
