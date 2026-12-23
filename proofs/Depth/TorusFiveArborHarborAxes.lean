import TorusFiveArborNarrowIsolate
import TorusFiveArborBarrierShut
namespace Torus.Pencil.Arbor.Depth.Harbor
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

def bigRows (p:ℕ) [Fact p.Prime] (S:ZMod p→Finset (ZMod p)):Finset (ZMod p):=
  univ.filter (fun i=>p<2*#(S i))

structure View (p:ℕ) [Fact p.Prime] (S:ZMod p→Finset (ZMod p)) (v:ZMod p→ZMod p):Prop where
  separate:∀i l h:ZMod p,l∈bigRows p S → h∈bigRows p S → l≠i → h≠i → l≠h →
    slope v i l≠slope v i h
  spare:∀i:ZMod p,∃E:Finset (ZMod p),#(S i)≤#E+1 ∧ ∀l:ZMod p,l≠i → slope v i l∉E

theorem turn (I:l≠i) (J:h≠i) (K:l≠h) (M:slope v₁ i l=slope v₁ i h):
    slope v₁ h i=slope v₁ h l:=by
  let r:=slope v₁ i l
  have E:Tree.shear v₁ r l=Tree.shear v₁ r i:=(shear_slope I).mpr rfl
  have Y:Tree.shear v₁ r h=Tree.shear v₁ r i:=(shear_slope J).mpr M.symm
  exact ((shear_slope J.symm).mp Y.symm).trans
    ((shear_slope K).mp (E.trans Y.symm)).symm

theorem View.extra (V:View p S v₁) (R:W⊆bigRows p S)
    (I:i∈W) (Y:l∉W):
    slope v₁ i l ∉ (W.erase i).image (slope v₁ i):=by
  intro L
  obtain ⟨j,J,M⟩:=mem_image.mp L
  obtain ⟨N,U⟩:=mem_erase.mp J
  have C:l≠i:=fun E=>Y (E.symm ▸ I)
  have D:j≠l:=fun E=>Y (E ▸ U)
  exact V.separate l i j (R I) (R U) C.symm D N.symm (turn N C D M)

end Torus.Pencil.Arbor.Depth.Harbor
