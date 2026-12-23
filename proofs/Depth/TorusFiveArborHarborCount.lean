import TorusFiveArborHarborInternal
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

theorem price {U:Finset ℕ} (H:Feasible p 2 5 z) (X:x<p^2)
    (R:U⊆range (p^2)) (M:∀y∈U,meets 2 2 z ρ x y):#U≤p:=by
  let F₀:=fun y:ℕ=>wt 2 2 ρ ((y:ℤ)-x) (z y-z x)
  have V:load 2 2 ρ z x≤p^1:=top_limit H.free (by decide) X _
  rw [pow_one] at V
  have K:=sum_le_sum_of_subset (f:=F₀) R
  apply le_trans _ (K.trans V)
  have L:(∑_∈U,1:ℕ)≤∑y∈U,F₀ y:=by
    apply sum_le_sum
    intro y Y
    obtain ⟨j,J,E,B⟩:=M _ Y
    unfold F₀
    rw [wt_exact _ _ J E,ite_eq_left B]
    exact Nat.pow_pos (prime p).pos
  simpa using L

theorem Pair.crossed (G:Pair p z A B) (D:Aligned p z A v₁)
    (I:l≠i) (J:h≠i) (K:l≠h) (V:slope v₁ i l=slope v₁ i h):
    #(row p z A l)+#(row p z A h)≤p:=by
  obtain ⟨α,X⟩:=G.has i
  let colset (u:F):=(row p z A u).image (slot p 1 u.val)
  have card (u:F):#(colset u)=#(row p z A u):=card_image_of_injective _ (slot_inj (prime p).pos u.val 1)
  have R (u:F):colset u⊆range (p^2):=by
    intro x Z
    obtain ⟨β,_,rfl⟩:=mem_image.mp Z
    exact mem_range.mpr (slot_lt (col u) β)
  have L:Disjoint (colset l) (colset h):=by
    apply disjoint_left.mpr
    intro y Y Z
    obtain ⟨β,_,rfl⟩:=mem_image.mp Y
    obtain ⟨γ,_,M⟩:=mem_image.mp Z
    exact away K _ _ M.symm
  rw [←card l,←card h,←card_union_of_disjoint L]
  apply price (ρ:=slope v₁ i h) G.good (slot_lt (col i) α) (union_subset (R l) (R h))
  intro y Y
  rcases mem_union.mp Y with Z|Z
  · obtain ⟨β,U,rfl⟩:=mem_image.mp Z
    exact G.reaches D I X U V
  obtain ⟨β,U,rfl⟩:=mem_image.mp Z
  exact G.reaches D J X U rfl

end Torus.Pencil.Arbor.Depth.Harbor
