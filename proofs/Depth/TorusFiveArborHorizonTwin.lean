import TorusFiveArborHorizonStrong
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

theorem Majority.twice (G:Majority p m z A B k) (i:F):
    ∃l:F,l≠i ∧ ∃x:ℕ,x∈high p m z A l k:=by
  by_contra! L
  have K:awaySize p m z A i≤#(outsideTags p m i)*k:=by
    unfold awaySize
    have U:∑x∈outsideTags p m i,#(pool p (m+1) z A x)≤∑_∈outsideTags p m i,k:=by
      apply sum_le_sum
      intro x X
      by_contra! R
      exact L (x:F) (others X) x (mem_filter.mpr ⟨in_tag (mem_range.mp (mem_sdiff.mp X).1),R⟩)
    simpa using U
  have E:=G.exact i
  have J:#(high p m z A i k)≤p^m:=(card_le_card (filter_subset _ _)).trans_eq (tags_size i m)
  have D:=congrArg (·*p^(m+1)) G.odd
  have S:=congrArg (·*k) (others_size (p:=p) i m)
  have Y:2*p^m≤p^(m+1):=by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (prime p).two_le
  nlinarith only [K,E,J,D,S,Y,G.more,row_split m z A i]

theorem Majority.tight_of (G:Majority p m z A B k)
    (X:x∈high p m z A i k) (Y:y∈tags p m i) (Z:y∉high p m z A i k):
    awaySize p m z A i=k*p^(m+1):=by
  have H:#(pool p (m+1) z A y)≤k:=le_of_not_gt (fun Q=>Z (mem_filter.mpr ⟨Y,Q⟩))
  have D:=G.toTable.sum (mem_range.mp (tags_in _ _ Y))
  have V:=G.size
  have O:=G.odd
  have J:=G.toTable.swap.limited Y (by omega)
  have S:=Nat.mul_le_mul_right (p^(m+1)) (show k+1≤#(pool p (m+1) z B y) by omega)
  nlinarith only [G.toTable.complement i,J,S,G.out X]

end

end Torus.Pencil.Arbor.Depth.Horizon
