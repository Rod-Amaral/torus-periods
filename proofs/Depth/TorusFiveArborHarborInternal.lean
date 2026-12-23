import TorusFiveArborHarborSheet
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

theorem Pair.full (G:Pair p z A B) (X:α∈row p z A i) (Y:β∈row p z A i)
    (I:β≠α):
    Full p 1 2 z (slope (colorAt p 1 2 z i.val) α β)
      (slot p 1 i.val α) (slot p 1 i.val β):=by
  refine ⟨slot_exact I,?_⟩
  apply tint_match (U:=(β.val:ℤ)-α.val) (G.next X Y)
  · simp only [slot,Nat.cast_add,Nat.cast_mul,Nat.cast_pow];ring
  simpa [slope,colorAt] using (div_mul_cancel₀
    (colorAt p 1 2 z i.val β-colorAt p 1 2 z i.val α) (sub_ne_zero.mpr I)).symm

theorem Pair.book (G:Pair p z A B) (X:α∈row p z A i):
    Set.InjOn (slope (colorAt p 1 2 z i.val) α) ↑((row p z A i).erase α):=by
  intro β Y γ Z L
  obtain ⟨D,U⟩:=mem_erase.mp Y
  obtain ⟨N,V⟩:=mem_erase.mp Z
  by_contra C
  have E:=G.full X V N
  rw [←L] at E
  exact (G.full X U D).alone G.good (slot_lt (col i) α) (slot_lt (col i) β)
    (slot_lt (col i) γ) ((slot_inj (prime p).pos i.val 1).ne (Ne.symm C))
    (.inr (by decide)) ⟨1,by decide,E⟩

theorem Pair.vacant (G:Pair p z A B) (D:Aligned p z A v₁) (i:F):
    ∃E:Finset F,#(row p z A i)≤#E+1 ∧ ∀l:F,l≠i→slope v₁ i l∉E:=by
  obtain ⟨α,X⟩:=G.has i
  refine ⟨((row p z A i).erase α).image (slope (colorAt p 1 2 z i.val) α),?_,?_⟩
  · rw [card_image_of_injOn (G.book X),card_erase_of_mem X]
    omega
  intro l I L
  obtain ⟨β,Y,R⟩:=mem_image.mp L
  obtain ⟨J,M⟩:=mem_erase.mp Y
  obtain ⟨γ,Z⟩:=G.has l
  exact (G.full X M J).alone G.good (slot_lt (col i) α) (slot_lt (col i) β)
    (slot_lt (col l) γ) (away I _ _) (.inr (by decide)) (G.reaches D I X Z R.symm)

end Torus.Pencil.Arbor.Depth.Harbor
