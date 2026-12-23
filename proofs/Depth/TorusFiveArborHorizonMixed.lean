import TorusFiveArborHorizonClash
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

theorem colored (O:5≤p) (H:Feasible p (m+2) (2*(m+2)+1) z)
    (K:Prefix p (m+2) (m+1) z) (L:∀u<p^(m+1),∀α:F,
      paint p (m+1) z u α=A ∨ paint p (m+1) z u α=B)
    (X:x<p^(m+1)):Active (paint p (m+1) z x):=by
  by_contra Q
  have P:2<p^(m+1):=lt_of_lt_of_le (by omega:2<p) (Nat.le_self_pow (by omega) _)
  have D:1<#((range (p^(m+1))).erase x):=by
    rw [card_erase_of_mem (mem_range.mpr X),card_range];omega
  obtain ⟨y,Y,w,W,N⟩:=one_lt_card.mp D
  obtain ⟨J,U⟩:=mem_erase.mp Y
  obtain ⟨I,V⟩:=mem_erase.mp W
  have E:=mem_range.mp U
  have F₀:=mem_range.mp V
  have R (u:ℕ) (R₀:u<p^(m+1)) (S:u≠x) (α:F):
      paint p (m+1) z u α≠paint p (m+1) z x 0:=
    fun D=>S (isolated (by omega) H K X Q R₀ D)
  have C (u v:ℕ) (R₁:u<p^(m+1)) (R₂:v<p^(m+1)) (L₁:u≠x) (L₂:v≠x) (a b:F):
      paint p (m+1) z u a=paint p (m+1) z v b:=by
    have :=R u R₁ L₁ a
    have :=R v R₂ L₂ b
    have :=L u R₁ a
    have :=L v R₂ b
    have :=L x X 0
    grind only
  apply N
  apply isolated (by omega) H K F₀ _ E (C y w E F₀ J I 0 0)
  rintro ⟨a,b,G⟩
  exact G (C w w F₀ F₀ I I a b)

end

end Torus.Pencil.Arbor.Depth.Horizon
