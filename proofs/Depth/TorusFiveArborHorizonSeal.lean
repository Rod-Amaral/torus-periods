import TorusFiveArborHorizonOuter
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

def Tight (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A i:ZMod p) (x:ℕ):Prop:=
  3≤#(pool p (m+1) z A x) ∧
  awaySize p m z A i+#(pool p (m+1) z A x)*p^(m+1)=p*p^(m+1)

theorem Table.none_left (T:Table p (m+1) z A B) (X:x∈tags p m i)
    (Q:Tight p m z A i x) (Y:y∈tags p m i) (β:F):
    ¬external p (m+1) z A x (slot p (m+1) y β) ρ:=by
  intro V
  let U:=seats p (m+1) z A (outsideTags p m i)
  have Z:slot p (m+1) y β∉U:=by
    intro W
    obtain ⟨w,J,L⟩:=mem_biUnion.mp W
    obtain ⟨γ,_,M⟩:=mem_image.mp L
    have E:=slot_same (mem_range.mp (tags_in _ _ Y)) (mem_range.mp (mem_sdiff.mp J).1)
      (α:=β) (β:=γ) (by change slot p (m+1) w γ=slot p (m+1) y β at M;unfold Same;rw [M];simp)
    exact (mem_sdiff.mp J).2 (E ▸ Y)
  have R:=T.bound (U:=insert (slot p (m+1) y β) U)
      (mem_range.mp (tags_in _ _ X)) Q.1 (by
    intro u L
    rcases mem_insert.mp L with rfl|L
    · exact ⟨ρ,V⟩
    exact T.from_outside X L)
  rw [card_insert_of_notMem Z] at R
  have C:#U=awaySize p m z A i:=seats_card (show outsideTags p m i⊆range (p^(m+1))
    from sdiff_subset) z A
  have :=Q.2
  omega

end

end Torus.Pencil.Arbor.Depth.Horizon
