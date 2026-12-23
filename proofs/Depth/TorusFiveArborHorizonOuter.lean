import TorusFiveArborHorizonRows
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

theorem step0 (X:x∈tags p m i) (Y:y∈tags p m l):Shift p 0 x y (l-i):=
  ⟨(y:ℤ)-x,by simp,by simp [tags_at X,tags_at Y]⟩

theorem Table.from_outside (T:Table p (m+1) z A B)
    (X:x∈tags p m i) (Y:y∈seats p (m+1) z A (outsideTags p m i)):
    ∃r:F,external p (m+1) z A x y r:=by
  obtain ⟨u,U,Z⟩:=mem_biUnion.mp Y
  obtain ⟨β,V,rfl⟩:=mem_image.mp Z
  have K:=mem_range.mp (tags_in _ _ X)
  have J:=mem_range.mp (mem_sdiff.mp U).1
  obtain ⟨α,C⟩:=T.get K
  have S:Shift p 0 x u ((u:F)-i):=⟨(u:ℤ)-x,by simp,by simp [tags_at X]⟩
  refine ⟨_,T.guest K J C (β:=β) S (by omega) (sub_ne_zero.mpr (others U)) ?_⟩
  rw [Nat.zero_add]
  exact T.first K J C V

theorem Table.limited (T:Table p (m+1) z A B) (X:x∈tags p m i)
    (C:3≤#(pool p (m+1) z A x)):
    awaySize p m z A i+#(pool p (m+1) z A x)*p^(m+1)≤p*p^(m+1):=by
  unfold awaySize
  rw [←seats_card (show outsideTags p m i⊆range (p^(m+1)) from sdiff_subset)]
  exact T.bound (mem_range.mp (tags_in _ _ X)) C (fun _ Y=>T.from_outside X Y)

end

end Torus.Pencil.Arbor.Depth.Horizon
