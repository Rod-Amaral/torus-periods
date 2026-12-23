import TorusFiveArborClusterCompare
namespace Torus.Pencil.Arbor.Depth.Cluster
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
variable {a₁ r₁ : ZMod p → ZMod p}
local instance : Fact (Nat.Prime 5):=⟨by decide⟩
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan
local notation "sprig" => Torus.Chain.Canopy.Last.branch
variable {P W : Finset (ZMod p)}
local notation "V5"=>ZMod 5
variable {G:ℕ→ZMod 5→ZMod 5}
variable {q₁ q₂ : ℕ→Prop}
open Torus.Pencil.Arbor.Depth.Tangent

theorem propagate (H:Feasible p (m+2) n z) (K:Prefix p (m+2) (m+1) z)
    (U:∀x<p^m,¬solid p m z x) :
    singles p (m+1) z=deep p (m+1) z:=by
  have E:blocks p m z=∅:=eq_empty_of_forall_notMem (fun x X=>
    U x (mem_range.mp (mem_filter.mp X).1) (mem_filter.mp X).2)
  have V:=compare H K
  rw [E,card_empty,mul_zero,add_zero] at V
  have W:0<p-1:=by have:=(prime p).two_le;omega
  symm
  exact eq_of_subset_of_card_le (fun _ X=>mem_filter.mpr
    ⟨(mem_filter.mp X).1,(mem_filter.mp X).2.1⟩) (Nat.le_of_mul_le_mul_left V W)

theorem sparse (O:2<p) (H:Feasible p (m+2) (2*(m+2)+b) z) (K:Prefix p (m+2) (m+1) z)
    (U:(p-1)*p^(m+1)+d*(p^2*(blocks p m z).card)≤d*((p-1)*(singles p (m+1) z).card)):
    p+(m+2)*(p-1)<4*d*p^(b+3):=by
  have V:=Nat.mul_le_mul_left d (compare H K)
  rw [mul_add,mul_left_comm d (p-1) (deep p (m+1) z).card] at V
  have J:0<p-1:=by omega
  have W:p^(m+1)≤d*(deep p (m+1) z).card:=Nat.le_of_mul_le_mul_left
    (Nat.le_of_add_le_add_right (U.trans V)) J
  rw [show 2*(m+2)+b=m+1+1+(b+(m+1))+1 by omega] at H
  exact Three.payout O H (asTogether K) (S:=deep p (m+1) z) (filter_subset _ _)
    (fun _ X=>pairOf (mem_filter.mp X).2) W

theorem gain (H:Feasible 5 (m+2) n z) (K:Prefix 5 (m+2) (m+1) z):
    4*5^(m+1)≤3000*(long (m+1) z).card+15625*(blocks 5 m z).card:=by
  have B:=compare H K
  have X:deep 5 (m+1) z⊆long (m+1) z:=fun _ Y=>
    mem_filter.mpr ⟨(mem_filter.mp Y).1,pairOf (mem_filter.mp Y).2⟩
  have R:=card_le_card X
  have D:=Tangent.count H K
  change 5^(m+1)≤125*(long (m+1) z).card+625*(singles 5 (m+1) z).card at D
  omega

end Torus.Pencil.Arbor.Depth.Cluster
