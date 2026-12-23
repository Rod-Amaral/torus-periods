import TorusFiveArborHorizonFind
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

theorem Majority.full (G:Majority p m z A B k) (X:x∈high p m z A i k)
    (Q:awaySize p m z A i=k*p^(m+1)):
    Tight p m z A i x:=by
  obtain ⟨U,L⟩:=mem_filter.mp X
  have P:=G.cap (mem_range.mp (tags_in _ _ U))
  have V:=G.size
  have O:=G.odd
  refine ⟨by omega,?_⟩
  rw [Q,←add_mul,show k+#(pool p (m+1) z A x)=p by omega]

theorem Majority.spread (G:Majority p m z A B k) (M:0<m) (X:x∈high p m z A i k)
    (Q:awaySize p m z A i=k*p^(m+1)) (Y:y∈tags p m i)
    (U:α∈pool p (m+1) z A x) (V:β∈pool p (m+1) z A y)
    (Z:tint p (m+2) z (slot p (m+1) y β)=tint p (m+2) z (slot p (m+1) x α)):
    ((y/p:ℕ):F)=((x/p:ℕ):F):=by
  have K:=(mem_filter.mp X).1
  have W:=mem_range.mp (tags_in _ _ K)
  have L:=mem_range.mp (tags_in _ _ Y)
  by_contra N
  have R:Shift p 1 x y (((y/p:ℕ):F)-((x/p:ℕ):F)):=by
    obtain ⟨u,_,rfl⟩:=mem_image.mp K
    obtain ⟨v,_,rfl⟩:=mem_image.mp Y
    exact ⟨(v:ℤ)-u,by rw [dx,pow_one],by simp [put_div]⟩
  apply G.toTable.none_left K (G.full X Q) Y β
    (ρ:=(tint p (1+(m+1+1)) z (slot p (m+1) y β)-tint p (1+(m+1+1)) z
      (slot p (m+1) x α))/(((y/p:ℕ):F)-((x/p:ℕ):F)))
  apply G.toTable.guest W L U R (by omega) (sub_ne_zero.mpr N)
  rw [Nat.one_add]
  exact equal_tint (G.toTable.first W L U V) Z

end

end Torus.Pencil.Arbor.Depth.Horizon
