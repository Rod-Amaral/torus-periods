import TorusFiveArborFalconMain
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

def paired (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) : Finset ℕ :=
  (range (p^m)).filter (Good p m m z)

theorem splitCount (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) :
    Tangent.hits p m z = #(paired p m z)+ #(singles p m z)*p := by
  simp only [Tangent.hits,tally,points,paired,singles,sum_add_distrib,←sum_filter,sum_const,
    smul_eq_mul,mul_one]

theorem density (O:7≤p) (H:Feasible p (m+1) n z) (K:Prefix p (m+1) m z)
    (U: #(colors m (paint p m z))≤d+2) :
    p^m ≤ p^d * (#(paired p m z)+ #(singles p m z)*p) := by
  rw [←splitCount]
  exact weighted O H K U

theorem limitAt (O:2<p) (H:Feasible p (m+1) (2*(m+1)+b) z) (K:Prefix p (m+1) m z)
    (D:p^m≤d* #(paired p m z)) :
    p+(m+1)*(p-1)<4*d*p^(b+3) := by
  rw [show 2*(m+1)+b=m+1+(b+m)+1 by omega] at H
  exact Three.payout O H (asTogether K) (S:=paired p m z) (filter_subset _ _)
    (fun _ X=>(mem_filter.mp X).2) D

theorem clean (O:7≤p) (H:Feasible p (m+1) (2*(m+1)+b) z) (K:Prefix p (m+1) m z)
    (U:∀x<p^m,Torus.Tree.Active (paint p m z x)) :
    p+(m+1)*(p-1)<4*p^(p+b+1) := by
  have E:singles p m z=∅:=eq_empty_of_forall_notMem fun _ X=>
    (mem_filter.mp X).2 (U _ (mem_range.mp (mem_filter.mp X).1))
  have D:=all O H K
  rw [splitCount,E,card_empty,zero_mul,add_zero] at D
  have V:=limitAt (by omega) H K D
  rwa [mul_assoc, ← pow_add,show p-2+(b+3)=p+b+1 by omega] at V

end

end Torus.Pencil.Arbor.Depth.Falcon
