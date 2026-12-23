import TorusFiveArborHorizonCost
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

variable {U:Finset ℕ}
def pane (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A:ZMod p) (x:ℕ):Finset ℕ:=
  (pool p m z A x).image (slot p m x)

def seats (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A:ZMod p) (U:Finset ℕ):Finset ℕ:=
  U.biUnion (pane p m z A)

theorem pane_size (z:ℕ→ℤ) (A:F) (m x:ℕ):
    #(pane p m z A x)=#(pool p m z A x):=
  card_image_of_injective _ (slot_inj (prime p).pos x m)

theorem seats_card (R:U⊆range (p^m)) (z:ℕ→ℤ) (A:F):
    #(seats p m z A U)=∑x∈U,#(pool p m z A x):=by
  unfold seats
  rw [card_biUnion]
  · simp_rw [pane_size]
  intro x X y Y N
  refine disjoint_left.mpr ?_
  intro u V W
  obtain ⟨α,D,rfl⟩:=mem_image.mp V
  obtain ⟨β,E,L⟩:=mem_image.mp W
  exact N (slot_same (mem_range.mp (R X)) (mem_range.mp (R Y)) (α:=α) (β:=β)
    (by change slot p m y β=slot p m x α at L; unfold Same;rw [L];simp))

def tags (p m:ℕ) [Fact p.Prime] (i:ZMod p):Finset ℕ:=
  (range (p^m)).image (put i)

theorem tags_in (i:F) (m:ℕ):tags p m i⊆range (p^(m+1)):=by
  intro x X
  obtain ⟨u,M,rfl⟩:=mem_image.mp X
  exact mem_range.mpr (put_lt i (mem_range.mp M))

theorem tags_size (i:F) (m:ℕ):#(tags p m i)=p^m:=by
  unfold tags
  rw [card_image_of_injective,card_range]
  intro x y L
  simpa only [put_div] using congrArg (fun u:ℕ=>u/p) L

theorem tags_at (Y:y∈tags p m i):(y:F)=i:=by
  obtain ⟨u,_,rfl⟩:=mem_image.mp Y
  exact put_cast _ _

end

end Torus.Pencil.Arbor.Depth.Horizon
