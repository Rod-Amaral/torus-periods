import TorusFiveArborBranchRayGulfBlock
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate

theorem Basin5.partner (G:Basin5 z f i o A) (J:i≠h) (R:r≠0)
    (W:∀x<3^5,f x=A→load 5 4 r z x≤30) (u:F) (P:54≤matrix f 4 h A):
    let k:=matrix f 4 h A
    let d:=fun j:F=>stripe 4 f (tint 3 4 z) A h (j+u)
    (30<d 0 ∨ 30<d 1 ∨ 30<d 2) ∧ d 0<k ∧ d 1<k ∧ d 2<k:=by
  obtain ⟨v,S⟩:=another G.grid G.core (lt_of_le_of_ne P (Ne.symm (G.no54 J)))
  have K:Basin5 z f h v A:=⟨G.grid,S,G.small⟩
  have E:=K.not_full R W
  refine ⟨?_,E _,E _,E _⟩
  dsimp only
  have :=K.card
  have :=shifted_sum f (tint 3 4 z) A h 4 u
  obtain ⟨B,Y⟩:=K.hole
  have D:stripe 4 f (tint 3 4 z) A h (B-u+u)=0:=by rwa [sub_add_cancel]
  rcases Torus.Pencil.Trio.cases3 (B-u) with Q|Q|Q <;>rw [Q] at D <;>omega

theorem Basin5.press (G:Basin5 z f i o A) (R:r≠0)
    (W:∀x<3^5,f x=A→load 5 4 r z x≤30):False:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  let g:=tint 3 4 z
  have P:=Gate.split (agree_digit G.grid.tint A) I J K W
  have E:=G.not_full R W
  have Z:=G.adjacent I J K
  rw [add_comm] at Z
  apply numbers (P 0) (P 1) (P 2) (stripe_sum 4 f g A i)
    (shifted_sum f g A h 4 (r*(h-i))) (shifted_sum f g A l 4 (r*(l-i)))
    G.card (by unfold matrix groupSize; exact (card_filter_le _ _).trans (card_range _).le)
    Z (beside G.grid G.core I J K) (G.adjacent J I K.symm)
    ⟨E 0,E 1,E 2⟩ _ (G.partner J R W _) (G.partner I R W _) G.wide G.wide G.wide
  obtain ⟨B,Y⟩:=G.hole
  rcases Torus.Pencil.Trio.cases3 B with rfl|rfl|rfl <;>simp [Y]

end Torus.Pencil.Arbor.Depth.BranchRay.Gulf
