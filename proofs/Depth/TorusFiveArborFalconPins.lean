import TorusFiveArborFalconSelect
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

def palette (g:ℕ→F→F) (x:ℕ) : Finset F := univ.image (g x)

def pins (m:ℕ) (g:ℕ→F→F) (x:ℕ) (A:F) : Finset (ℕ × F) :=
  ((range m) ×ˢ univ).filter (fun e=>e.2≠0 ∧
    ∀y<p^m,∀ξ:F,ξ≠0 → Shift p e.1 x y ξ → ∀β:F,g y β≠A+e.2*ξ)

def usage (m:ℕ) (g:ℕ→F→F) (x:ℕ) : ℕ := ∑ A ∈ palette g x, #(pins m g x A)

theorem mem_pins :
    (j,ρ)∈pins m g x A ↔ j<m ∧ ρ≠0 ∧
    ∀y<p^m,∀ξ:F,ξ≠0 → Shift p j x y ξ → ∀β:F,g y β≠A+ρ*ξ := by
  simp [pins]

theorem sub_colors (X:x<p^m) : palette g x ⊆ colors m g := by
  intro A Y
  obtain ⟨α,_,rfl⟩:=mem_image.mp Y
  exact present X _ _

theorem topCost (X:x<p^m) (Y:A∈palette g (put i x)) :
    #((pins (m+1) g (put i x) A).filter fun e=>e.1=0) ≤
      #(rays (layout m g) i A) := by
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨j,r⟩ V
    obtain ⟨W,E⟩:=mem_filter.mp V
    change j=0 at E
    subst j
    obtain ⟨_,R,U⟩:=mem_pins.mp W
    refine mem_rays.mpr ⟨R,sub_colors (g:=sprig g i) X Y,?_⟩
    intro l L B
    obtain ⟨y,Z,β,Q⟩:=mem_colors.mp B
    exact U _ (put_lt l Z) _ (sub_ne_zero.mpr L) (Shift.put_diff i l x y) _ Q
  intro e V e' V' D
  exact Prod.ext ((mem_filter.mp V).2.trans (mem_filter.mp V').2.symm) D

theorem insideCost (m:ℕ) (g:ℕ→F→F) (i A:F) (x:ℕ) :
    #((pins (m+1) g (put i x) A).filter fun e=>¬e.1=0) ≤
      #(pins m (sprig g i) x A) := by
  apply card_le_card_of_injOn (fun e:ℕ × F=>(e.1-1,e.2))
  · rintro ⟨j,r⟩ V
    obtain ⟨W,E⟩:=mem_filter.mp V
    change j≠0 at E
    obtain ⟨J,R,U⟩:=mem_pins.mp W
    apply mem_pins.mpr
    refine ⟨by omega,R,?_⟩
    intro y Y ξ T B
    have D:=B.put_same i
    rw [Nat.sub_add_cancel (by omega:1≤j)] at D
    exact U _ (put_lt i Y) _ T D
  intro e V e' V' D
  obtain ⟨_,L⟩:=mem_filter.mp V
  obtain ⟨_,R⟩:=mem_filter.mp V'
  exact Prod.ext (by have Q:e.1-1=e'.1-1:=congrArg Prod.fst D;omega) (by have W:=congrArg Prod.snd D;exact W)

end

end Torus.Pencil.Arbor.Depth.Falcon
