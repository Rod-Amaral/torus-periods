import TorusFiveArborHorizonMap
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

theorem Majority.count (G:Majority p m z A B k) (M:0<m)
    (Q:awaySize p m z A i=k*p^(m+1))
    (Y:y∈tags p m l) (I:i≠l):
    #(high p m z A i k)≤#(visit p (m+1) z A y)*p^(m-1):=by
  obtain ⟨β,V⟩:=G.toTable.get (mem_range.mp (tags_in _ _ Y))
  choose! f F₀ using fun x (U:x∈high p m z A i k)=>
    G.toTable.get (mem_range.mp (tags_in _ _ (mem_filter.mp U).1))
  let a (x:ℕ):=ray p m z i l (f x) β x y
  let b (x:ℕ):=(a x,x/p/p)
  have R:(high p m z A i k).image b⊆visit p (m+1) z A y ×ˢ range (p^(m-1)):=by
    intro w W
    obtain ⟨x,X,rfl⟩:=mem_image.mp W
    have H:=(mem_filter.mp X).1
    refine mem_product.mpr ⟨G.toTable.from_row H Y I (F₀ _ X) V,mem_range.mpr ?_⟩
    obtain ⟨u,U,rfl⟩:=mem_image.mp H
    change put i u/p/p<p^(m-1)
    rw [put_div,Nat.div_lt_iff_lt_mul (prime p).pos,←pow_succ,Nat.sub_add_cancel M]
    exact mem_range.mp U
  have K:Set.InjOn b ↑(high p m z A i k):=by
    intro x X w W E
    have Z:=congrArg Prod.fst E
    change a x=a w at Z
    unfold a ray at Z
    have L:=(div_left_inj₀ (sub_ne_zero.mpr I)).mp Z
    have U:=G.spread M W Q (mem_filter.mp X).1 (F₀ w W) (F₀ x X) (sub_left_inj.mp L)
    exact restore (mem_filter.mp W).1 (mem_filter.mp X).1 U (congrArg Prod.snd E)
  have L:=card_le_card R
  rwa [card_image_of_injOn K,card_product,card_range] at L

end

end Torus.Pencil.Arbor.Depth.Horizon
