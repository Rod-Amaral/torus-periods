import TorusFiveArborHorizonEqual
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

theorem Sharp.many (T:Sharp P v₁) (V:Shows P W v₁) (O:2<p) (C:3≤#P):#P≤#W:=by
  by_contra! L
  obtain ⟨i,I⟩:=card_pos.mp (show 0<#P by omega)
  have E:=card_erase_of_mem I
  obtain ⟨l,X,h,Y,K⟩:=one_lt_card.mp (show 1<#(P.erase i) by omega)
  obtain ⟨J,U⟩:=mem_erase.mp X
  obtain ⟨M,R⟩:=mem_erase.mp Y
  have B:=T.sign V L I U J
  have D:=T.sign V L I R M
  have Q:=T.sign V L R U K
  have Z:prodAt P i≠0:=prod_ne_zero_iff.mpr (fun _ A=>sub_ne_zero.mpr (mem_erase.mp A).1)
  have N:(2:F)≠0:=by
    intro W
    have H:=congrArg ZMod.val (show ((2:ℕ):ZMod p)=0 by simpa using W)
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt O,ZMod.val_zero] at H
    omega
  apply mul_ne_zero N Z
  linear_combination B+D-Q

end Torus.Pencil.Arbor.Depth.Horizon
