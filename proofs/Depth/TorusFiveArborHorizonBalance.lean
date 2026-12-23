import TorusFiveArborHorizonTotals
import TorusFiveArborBarrierShut
namespace Torus.Pencil.Arbor.Depth.Horizon
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

variable {S : ZMod p → Finset (ZMod p)} {C D : ZMod p}
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan
local notation "sprig" => Torus.Chain.Canopy.Last.branch
variable {P W : Finset (ZMod p)}
open Torus.Pencil.Arbor.Depth.Tangent
open Torus.Pencil.Arbor.Depth.Cluster

open Torus.Pencil.Arbor.Depth.Narrow
variable {v₁ v₂ v₃ : ZMod p → ZMod p}
open Torus.Chain.Canopy Torus.Compression.Pivot.Majority.Rays.Fan.Tall
open Torus.Pencil.Arbor.Depth.Harbor

noncomputable section

structure Majority (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A B:ZMod p) (k:ℕ) extends
    Table p (m+1) z A B where
  odd:p=2*k+1
  more:p*p^(m+1)<2*totalSize p m z A

theorem Majority.cap (G:Majority p m z A B k) (X:x<p^(m+1)):
    #(pool p (m+1) z A x)≤k+1:=by
  by_contra! L
  have P:=G.size
  have R:=G.odd
  have K:=G.toTable.limited (in_tag X) (by omega)
  have V:=row_split m z A (x:F)
  have J:=total_row z A (x:F) m
  have W:=G.more
  have U:=Nat.mul_le_mul_right (p^(m+1)) (show k+2≤#(pool p (m+1) z A x) by omega)
  have D:=congrArg (·*p^(m+1)) R
  nlinarith only [K,V,J,W,U,D,Nat.pow_pos (prime p).pos (n:=m+1)]

theorem Majority.floorB (G:Majority p m z A B k) (X:x<p^(m+1)):
    k≤#(pool p (m+1) z B x):=by
  have :=G.cap X
  have :=G.toTable.sum X
  have :=G.odd
  omega

theorem others_size (i:F) (m:ℕ):#(outsideTags p m i)+p^m=p^(m+1):=by
  unfold outsideTags
  rw [←tags_size i m,card_sdiff_add_card_eq_card (tags_in _ _),card_range]

theorem Majority.floorA (G:Majority p m z A B k) (X:x<p^(m+1)):
    k≤#(pool p (m+1) z A x):=by
  by_contra! L
  have P:=G.size
  have R:=G.odd
  have Z:=G.toTable.sum X
  have K:=G.toTable.swap.limited (in_tag X) (by omega)
  have V:=Nat.mul_le_mul_right (p^(m+1)) (show k+2≤#(pool p (m+1) z B x) by omega)
  have Y:#(outsideTags p m (x:F))*k≤awaySize p m z B (x:F):=by
    simpa only [sum_const,smul_eq_mul,awaySize] using
      sum_le_sum (s:=outsideTags p m (x:F)) (f:=fun _=>k)
        (g:=fun v=>#(pool p (m+1) z B v)) (fun v U=>G.floorB (mem_range.mp (mem_sdiff.mp U).1))
  have C:=congrArg (·*k) (others_size (x:F) m)
  have D:=congrArg (·*p^(m+1)) R
  have U:p^m*k<p^(m+1):=by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (prime p).pos)
  nlinarith only [C,D,U,K,V,Y]

end

end Torus.Pencil.Arbor.Depth.Horizon
