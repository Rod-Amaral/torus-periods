import TorusFiveArborHarborMin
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

def Sharp (P:Finset (ZMod p)) (v:ZMod p→ZMod p):Prop:=
  ∀i∈P,Set.InjOn (slope v i) ↑(P.erase i)

def Shows (P W:Finset (ZMod p)) (v:ZMod p→ZMod p):Prop:=
  ∀i∈P,∀l∈P,l≠i→slope v i l∈W

theorem Sharp.equal (T:Sharp P v₁) (V:Shows P W v₁) (L:#W<#P) (I:i∈P):
    (P.erase i).image (slope v₁ i)=W:=by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x X
    obtain ⟨l,Y,rfl⟩:=mem_image.mp X
    exact V i I l (mem_erase.mp Y).2 (mem_erase.mp Y).1
  rw [card_image_of_injOn (T i I),card_erase_of_mem I]
  omega

theorem Sharp.puncture (T:Sharp P v₁) (V:Shows P W v₁) (L:#W<#P) (I:i∈P)
    (J:l∈P) (N:l≠i):
    ((P.erase i).erase l).image (slope v₁ i)=W.erase (slope v₁ i l):=by
  rw [←T.equal V L I]
  ext u
  constructor
  · intro X
    obtain ⟨a,Y,rfl⟩:=mem_image.mp X
    obtain ⟨U,B⟩:=mem_erase.mp Y
    exact mem_erase.mpr ⟨fun Q=>U (T i I B (mem_erase.mpr ⟨N,J⟩) Q),mem_image.mpr ⟨a,B,rfl⟩⟩
  intro X
  obtain ⟨B,Y⟩:=mem_erase.mp X
  obtain ⟨a,Z,rfl⟩:=mem_image.mp Y
  exact mem_image.mpr ⟨a,mem_erase.mpr ⟨fun E=>B (by rw [E]),Z⟩,rfl⟩

theorem symmetry (v:F→F) (N:l≠i):slope v i l=slope v l i:=by
  apply (shear_slope N).mp
  exact ((shear_slope N.symm).mpr rfl).symm

theorem determinant (v:F→F) (N:l≠i) (X:h≠i) (Y:h≠l):
    (h-i)*(slope v i h-slope v i l)=(h-l)*(slope v l h-slope v i l):=by
  have K:(h-i)*slope v i h=v h-v i:=mul_div_cancel₀ _ (sub_ne_zero.mpr X)
  have L:(h-l)*slope v l h=v h-v l:=mul_div_cancel₀ _ (sub_ne_zero.mpr Y)
  have U:(l-i)*slope v i l=v l-v i:=mul_div_cancel₀ _ (sub_ne_zero.mpr N)
  linear_combination K-L-U

end Torus.Pencil.Arbor.Depth.Horizon
