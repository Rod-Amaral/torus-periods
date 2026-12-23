import TorusFiveArborHarborAxes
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

theorem View.meet (V:View p S v₁) (R:W⊆bigRows p S)
    (Q:p<2*#W) (I:i∈W) (Y:l∉W) (Z:h∉W):
    slope v₁ i l=slope v₁ i h:=by
  by_contra C
  let T:=(W.erase i).image (slope v₁ i)
  have D:#T=#W-1:=by
    unfold T
    rw [card_image_of_injOn,card_erase_of_mem I]
    intro x X y U E
    obtain ⟨L,J⟩:=mem_erase.mp X
    obtain ⟨M,K⟩:=mem_erase.mp U
    by_contra N
    exact V.separate i x y (R J) (R K) L M N E
  obtain ⟨E,M,N⟩:=V.spare i
  have K:Disjoint T E:=by
    apply disjoint_left.mpr
    intro x X L
    obtain ⟨j,J,rfl⟩:=mem_image.mp X
    exact N _ (mem_erase.mp J).1 L
  have J (u:F) (U:u∉W):slope v₁ i u∉T∪E:=by
    intro P
    rcases mem_union.mp P with L|L
    · exact V.extra R I U L
    exact N u (fun B=>U (B.symm ▸ I)) L
  have B:=card_le_univ (insert (slope v₁ i l) (insert (slope v₁ i h) (T∪E)))
  rw [card_insert_of_notMem (by simpa only [mem_insert,not_or] using And.intro C (J l Y)),
    card_insert_of_notMem (J h Z),card_union_of_disjoint K,ZMod.card] at B
  have :=(mem_filter.mp (R I)).2
  omega

end Torus.Pencil.Arbor.Depth.Harbor
