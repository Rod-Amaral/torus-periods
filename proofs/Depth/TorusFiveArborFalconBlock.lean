import TorusFiveArborFalconDensity
import TorusFiveArborBarrierShut
namespace Torus.Pencil.Arbor.Depth.Falcon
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
open Torus.Pencil.Arbor.Depth.Horizon

theorem whenNoBlock (O:7≤p) (H:Feasible p (m+2) (2*(m+2)+b) z) (K:Prefix p (m+2) (m+1) z)
    (U:∀x<p^m,¬solid p m z x) :
    p+(m+2)*(p-1)<4*(p+1)*p^(p+b+1) := by
  have E:singles p (m+1) z ⊆ paired p (m+1) z := by
    rw [propagate H K U]
    intro x X
    exact mem_filter.mpr ⟨(mem_filter.mp X).1, pairOf (mem_filter.mp X).2⟩
  have D:=all O H K
  rw [splitCount] at D
  have V:p^(m+1)≤((p+1)*p^(p-2))* #(paired p (m+1) z) := by
    apply D.trans
    rw [mul_comm (p+1),mul_assoc]
    apply Nat.mul_le_mul_left
    rw [add_mul,one_mul,mul_comm p, add_comm _ (#(paired p (m+1) z))]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right p (card_le_card E)) _
  have B:=limitAt (by omega) H K V
  rwa [←mul_assoc 4,mul_assoc (4*(p+1)),←pow_add,show p-2+(b+3)=p+b+1 by omega] at B

theorem atOne (O:7≤p) (H:Feasible p (m+2) (2*(m+2)+1) z) (K:Prefix p (m+2) (m+1) z) :
    p+(m+2)*(p-1)<4*(p+1)*p^(p+2) :=
  whenNoBlock O H K (fun _ X=>no_constant (by omega) H K X)

end

end Torus.Pencil.Arbor.Depth.Falcon
