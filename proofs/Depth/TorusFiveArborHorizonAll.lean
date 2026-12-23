import TorusFiveArborHorizonMixed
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

theorem three (O:5≤p) (H:Feasible p (m+2) (2*(m+2)+1) z)
    (K:Prefix p (m+2) (m+1) z) (A B:F):
    ∃x<p^(m+2),tint p (m+1) z x≠A ∧ tint p (m+1) z x≠B:=by
  by_cases M:0<m
  · by_contra! R
    have L:∀u<p^(m+1),∀α:F,paint p (m+1) z u α=A ∨ paint p (m+1) z u α=B:=
      fun u U α=>or_iff_not_imp_left.mpr (R _ (slot_lt U α))
    have E:∀x<p^(m+1),∃α β:F,paint p (m+1) z x α=A ∧ paint p (m+1) z x β=B ∧ A≠B:=by
      intro i I
      obtain ⟨α,β,V⟩:=colored O H K L I
      rcases L i I α with X|X <;>rcases L i I β with Y|Y
      · exact False.elim (V (X.trans Y.symm))
      · exact ⟨α,β,X,Y,fun D=>V ((X.trans D).trans Y.symm)⟩
      · exact ⟨β,α,Y,X,fun D=>V (X.trans (D.symm.trans Y.symm))⟩
      exact False.elim (V (X.trans Y.symm))
    obtain ⟨_,_,_,_,I⟩:=E 0 (Nat.pow_pos (prime p).pos)
    have G:Table p (m+1) z A B:=by
      refine ⟨H,K,O,I,?_,?_,L⟩
      · intro x X
        obtain ⟨α,_,U,_⟩:=E x X
        exact ⟨α,U⟩
      intro x X
      obtain ⟨_,β,_,U,_⟩:=E x X
      exact ⟨β,U⟩
    exact G.impossible M
  rw [show m=0 by omega] at H K ⊢
  exact Harbor.digits O H K A B

end

end Torus.Pencil.Arbor.Depth.Horizon
