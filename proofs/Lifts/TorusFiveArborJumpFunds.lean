import TorusFiveArborJumpCut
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

def Funds (p m b q:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  ∀x<p^(m+1),waste p (m+1) b z x≤q*p^m

theorem funds (H:Feasible p (m+1) (m+1+(m+C+1)) z):Funds p m (m+C) (C*(p-1)+1) z:=by
  intro x X
  have K:=H.waste_bound le_rfl X
  rw [show (m+C+1)*(p-1)+1=(m+1)*(p-1)+(C*(p-1)+1) by ring,add_mul _ _ (p^m)] at K
  exact Nat.le_of_add_le_add_left K

theorem Funds.pos (O:2<p) (H:Feasible p (m+1) (m+1+(b+1)) z)
    (F:Funds p m b q z):0<q:=by
  obtain ⟨x,X,V⟩:=H.short1 O
  have B:=F x X
  have U:=Nat.le_of_mul_le_mul_left V (prime p).pos
  have L:=Nat.pow_pos (prime p).pos (n:=m)
  exact Nat.pos_of_mul_pos_right (L.trans_le (U.trans B))

theorem Funds.down (F:Funds p (m+1) b q z) (L:Lip p z) (i:ZMod p):
    Funds p m b q (child z i):=by
  intro x X
  have A:=(waste_branch L i (m+1) b x).trans (F _ (put_lt i X))
  rw [pow_succ',mul_left_comm q p] at A
  exact Nat.le_of_mul_le_mul_left A (prime p).pos

theorem Funds.cut (F:Funds p m (b+1) q z) (L:Lip p z) (Q:Quiet p (m+1) z):
    Funds p m b q (Torus.Tree.cut p (m+1) z):=
  fun _ X=>(waste_shift L Q X _).trans (F _ X)

def Toll (p m b:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (i:ZMod p):Prop:=
  ∀x<p^(m+1),p^(m+1)+p*waste p (m+1) b (child z i) x≤waste p (m+2) b z (put i x)

theorem Funds.charged (F:Funds p (m+1) b q z) (T:Toll p m b z I):
    Funds p m b (q-1) (child z I):=by
  intro x X
  have A:=(T x X).trans (F _ (put_lt I X))
  rw [pow_succ',mul_left_comm q p,←mul_add] at A
  have B:=Nat.le_of_mul_le_mul_left A (prime p).pos
  rw [Nat.sub_mul,one_mul]
  omega

theorem pay_flat (H:Feasible p (m+2) n z) (L:¬Quiet p (m+2) z)
    (A:¬Active (root p z)) (R:Rise p m z I) (b:ℕ):Toll p m b z I:=by
  have Q:=(rise_iff H.lip L).mp R
  intro x X
  have U:=H.exit_holes L A Q 1 (mem_units.mpr one_ne_zero) x X
  exact le_trans (Nat.add_le_add_right U.gap _) (waste_single H.lip one_ne_zero Q x b)

end Jump

end Torus.Chain.Canopy
