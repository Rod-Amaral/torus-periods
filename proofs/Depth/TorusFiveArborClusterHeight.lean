import TorusFiveArborClusterSpread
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

theorem varied (H:Feasible 5 (m+2) (2*(m+2)+b) z) (K:Prefix 5 (m+2) (m+1) z)
    (U:∀x<5^m,¬solid 5 m z x):
    5+4*(m+2)<24*5^(b+6):=by
  have E:blocks 5 m z=∅:=eq_empty_of_forall_notMem (fun x X=>
    U x (mem_range.mp (mem_filter.mp X).1) (mem_filter.mp X).2)
  have D:=gain H K
  rw [E,card_empty] at D
  have R:=Tangent.height H K (d:=750) (by omega)
  rw [show b+6=3+(b+3) by omega,pow_add _ 3,←mul_assoc]
  exact R

theorem few (H:Feasible 5 (m+2) (2*(m+2)+b) z) (K:Prefix 5 (m+2) (m+1) z)
    (U:3125*(blocks 5 m z).card≤2*5^m):
    5+4*(m+2)<48*5^(b+6):=by
  have D:=gain H K
  have R:=Tangent.height H K (d:=1500) (by rw [pow_succ] at D ⊢;omega)
  rw [show b+6=3+(b+3) by omega,pow_add _ 3,←mul_assoc]
  exact R

end Torus.Pencil.Arbor.Depth.Cluster
