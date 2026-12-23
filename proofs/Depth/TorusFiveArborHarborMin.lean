import TorusFiveArborHarborSplit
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

theorem needs_three (O:5≤p) (H:Feasible p 2 5 z) (K:Prefix p 2 1 z)
    (A B:F):¬Duo p z A B:=by
  intro M
  have E:∀i:F,∃α β:F,paint p 1 z i.val α=A ∧ paint p 1 z i.val β=B ∧ A≠B:=by
    intro i
    obtain ⟨α,β,V⟩:=mixed O H K M i
    rcases M i α with X|X <;>rcases M i β with Y|Y
    · exact False.elim (V (X.trans Y.symm))
    · exact ⟨α,β,X,Y,fun D=>V ((X.trans D).trans Y.symm)⟩
    · exact ⟨β,α,Y,X,fun D=>V (X.trans (D.symm.trans Y.symm))⟩
    exact False.elim (V (X.trans Y.symm))
  have W:∀x<p^1,∃α β:F,paint p 1 z x α=A ∧ paint p 1 z x β=B ∧ A≠B:=by
    intro x X
    have V:=E (x:F)
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using X)] at V
    exact V
  obtain ⟨_,_,_,_,I⟩:=E 0
  have G:Pair p z A B:=by
    refine ⟨H,K,I,?_,?_⟩
    · intro x X
      obtain ⟨α,_,U,_⟩:=W x X
      exact ⟨α,U⟩
    intro x X
    obtain ⟨_,β,_,U,_⟩:=W x X
    exact ⟨β,U⟩
  exact G.not_duo O M

theorem digits (O:5≤p) (H:Feasible p 2 5 z) (K:Prefix p 2 1 z)
    (A B:F):∃x<p^2,tint p 1 z x≠A ∧ tint p 1 z x≠B:=by
  by_contra! R
  apply needs_three O H K A B
  exact fun i α=>or_iff_not_imp_left.mpr (R _ (slot_lt (col i) α))

end Torus.Pencil.Arbor.Depth.Harbor
