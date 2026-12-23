import TorusFiveArborHorizonBalance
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

def high (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A i:ZMod p) (k:ℕ):Finset ℕ:=
  (tags p m i).filter (fun x=>k<#(pool p (m+1) z A x))

theorem Majority.exact (G:Majority p m z A B k) (i:F):
    insideSize p m z A i=p^m*k+#(high p m z A i k):=by
  unfold insideSize high
  rw [card_filter]
  have K:(∑_∈tags p m i,k)=p^m*k:=by simp [tags_size]
  rw [←K,←sum_add_distrib]
  apply sum_congr rfl
  intro x X
  have P:=mem_range.mp (tags_in _ _ X)
  have :=G.cap P
  have :=G.floorA P
  split <;>omega

theorem Majority.out (G:Majority p m z A B k) (X:x∈high p m z A i k):
    awaySize p m z A i≤k*p^(m+1):=by
  obtain ⟨U,L⟩:=mem_filter.mp X
  have O:=G.odd
  have :=G.size
  have V:=G.toTable.limited U (by omega)
  have S:=Nat.mul_le_mul_right (p^(m+1)) (show k+1≤#(pool p (m+1) z A x) by omega)
  have D:=congrArg (·*p^(m+1)) O
  nlinarith only [V,S,D]

theorem Majority.filled (G:Majority p m z A B k) (X:x∈high p m z A i k):
    p^m<2*#(high p m z A i k):=by
  have K:=G.out X
  have L:=G.exact i
  have D:=congrArg (·*p^(m+1)) G.odd
  have E:=congrArg (p^m*·) G.odd
  rw [←pow_succ] at E
  nlinarith only [K,L,D,E,G.more,row_split m z A i]

end

end Torus.Pencil.Arbor.Depth.Horizon
