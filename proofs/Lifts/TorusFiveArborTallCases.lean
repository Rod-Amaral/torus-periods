import TorusFiveArborTallLevels
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

theorem Avoid.spread (H:Feasible p m (m+(a+t+h)+1) z) (M:0<m) (L:S⊆range (p^m))
    (K:Together p t z S) (B:Avoid m (a+t) z r S) (D:b≤m):
    (p+b*(p-1))*S.card≤p^a*(p*(Tall.budget p m h+p^b)):=by
  by_cases Z:S.card=0
  · simp [Z]
  obtain ⟨x,_,F⟩:=path K (card_pos.mp (show 0<S.card by omega)) a
  let W:=level p (a+t) z S x
  have C:Together p (a+t) z W:=by
    intro u U v Y
    have I:=dvd_sub (mem_filter.mp Y).2 (mem_filter.mp U).2
    rwa [sub_sub_sub_cancel_right] at I
  have X:W⊆S:=filter_subset _ _
  have E:Avoid m (a+t) z r W:=fun u U v V=>B _ (X U) _ (X V)
  apply le_trans (Nat.mul_le_mul_left _ (F a le_rfl))
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (E.low_ratio H M (X.trans L) C D)

theorem level729_6 (H:Feasible 3 6 14 z) (L:S⊆range 729) (K:Together 3 6 z S)
    (R:2*k+298≤S.card+1) (r:ZMod 3): Pairs (meets 6 6 z r) S k :=
  levels (h:=1) (d:=6) (b:=298) H (by decide) L K r (by decide) R

theorem level729_5 (H:Feasible 3 6 14 z) (L:S⊆range 729) (K:Together 3 5 z S)
    (R:2*k+432≤S.card+1) (r:ZMod 3): Pairs (meets 6 5 z r) S k :=
  levels (h:=2) (d:=5) (b:=432) H (by decide) L K r (by decide) R

theorem level729_4 (H:Feasible 3 6 14 z) (L:S⊆range 729) (K:Together 3 4 z S)
    (R:2*k+514≤S.card+1) (r:ZMod 3): Pairs (meets 6 4 z r) S k :=
  levels (h:=3) (d:=4) (b:=514) H (by decide) L K r (by decide) R

theorem level729_3 (H:Feasible 3 6 14 z) (L:S⊆range 729) (K:Together 3 3 z S)
    (R:2*k+648≤S.card+1) (r:ZMod 3): Pairs (meets 6 3 z r) S k :=
  levels (h:=4) (d:=3) (b:=648) H (by decide) L K r (by decide) R

theorem level243_5 (H:Feasible 3 5 12 z) (L:S⊆range 243) (K:Together 3 5 z S)
    (R:2*k+122≤S.card+1) (r:ZMod 3): Pairs (meets 5 5 z r) S k :=
  levels (h:=1) (d:=5) (b:=122) H (by decide) L K r (by decide) R

theorem level243_4 (H:Feasible 3 5 12 z) (L:S⊆range 243) (K:Together 3 4 z S)
    (R:2*k+162≤S.card+1) (r:ZMod 3): Pairs (meets 5 4 z r) S k :=
  levels (h:=2) (d:=4) (b:=162) H (by decide) L K r (by decide) R

theorem level243_3 (H:Feasible 3 5 12 z) (L:S⊆range 243) (K:Together 3 3 z S)
    (R:2*k+216≤S.card+1) (r:ZMod 3): Pairs (meets 5 3 z r) S k :=
  levels (h:=3) (d:=3) (b:=216) H (by decide) L K r (by decide) R

end Torus.Chain.Canopy
