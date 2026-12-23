import TorusFiveArborHarborCount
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

theorem Pair.small (G:Pair p z A B) (O:5≤p):
    2*#(bigRows p (row p z A))≤p:=by
  obtain ⟨v,D⟩:=G.pick
  have V:View p (row p z A) v:=by
    refine ⟨?_,G.vacant D⟩
    intro i l h L T I J K E
    have :=(mem_filter.mp L).2
    have :=(mem_filter.mp T).2
    have :=G.crossed D I J K E
    omega
  exact V.minority O

def Duo (p:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A B:ZMod p):Prop:=
  ∀i α:ZMod p,paint p 1 z i.val α=A ∨ paint p 1 z i.val α=B

theorem cover (M:Duo p z A B) (i:F):p≤#(row p z A i)+#(row p z B i):=by
  have K:(univ:Finset F)⊆row p z A i ∪ row p z B i:=by
    intro α X
    rcases M i α with L|L
    · exact mem_union_left _ (mem_filter.mpr ⟨X,L⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨X,L⟩)
  simpa only [card_univ,ZMod.card] using (card_le_card K).trans (card_union_le _ _)

end Torus.Pencil.Arbor.Depth.Harbor
