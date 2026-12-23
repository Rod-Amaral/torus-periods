import TorusFiveArborFalconTree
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

theorem pinOf (H:Feasible p (m+1) n z) (K:Prefix p (m+1) m z)
    (X:x<p^m) (U:w<p^(m+1)) (B:Full p m d z ρ (slot p m x α) w)
    (R:ρ≠0) (D:0<d) (V:d≤m):
    (m-d,ρ)∈pins m (paint p m z) x (paint p m z x α) := by
  refine mem_pins.mpr ⟨by omega,R,?_⟩
  intro y Y ξ T W γ E
  have B₀:=W.slots (by omega:m-d<m) α γ
  have A:slot p m y γ≠w:=by
    intro I
    have Q:=(B₀.exact T).2
    rw [I] at Q
    exact Q ((pow_dvd_pow _ (by omega:m-d+1≤m)).trans B.1.1)
  apply B.alone H (slot_lt X _) U (slot_lt Y _) A (.inl R)
  apply B₀.meets T (by omega)
  · rw [Nat.sub_add_cancel V]
    exact K _ (slot_lt X _) _ (slot_lt Y _)
  rw [Nat.sub_add_cancel V]
  exact E

theorem assign (H:Feasible p (m+1) n z) (K:Prefix p (m+1) m z)
    (X:x<p^m) (Q:¬Good p m m z x)
    (N:β≠α) (V:paint p m z x β=paint p m z x α):
    ∃e∈pins m (paint p m z) x (paint p m z x α),
      Full p m (m-e.1) z e.2 (slot p m x α) (slot p m x β) := by
  have D:(p:ℤ)^(m+1)∣z (slot p m x β)-z (slot p m x α):=
    equal_tint (K _ (slot_lt X _) _ (slot_lt X _)) V
  obtain ⟨j,J,r,R,W⟩:=allocate (slot_exact N) D m
  have L:j≠m:=by
    intro L
    subst j
    apply Q
    refine ⟨α,β,N,?_⟩
    have E:=Int.modEq_iff_dvd.mp W.2
    have B:(p:ℤ)^(m+(m+1))∣(p:ℤ)^(m+1)*r.val*((slot p m x β:ℤ)-slot p m x α):=by
      obtain ⟨v,O⟩:=W.1.1
      exact ⟨r.val*v,by rw [O,pow_add];ring⟩
    have Z:=dvd_sub B ((pow_dvd_pow _ (by omega:m+(m+1)≤m+1+(m+1))).trans E)
    rw [sub_sub_cancel] at Z
    exact Z
  refine ⟨_,pinOf H K X (slot_lt X _) W (R.resolve_right L) (by omega) (by omega),?_⟩
  rw [show m-(m-(j+1))=j+1 by omega]
  exact W

end

end Torus.Pencil.Arbor.Depth.Falcon
