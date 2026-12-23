import TorusFiveArborPassagePair
namespace Torus.Pencil.Arbor.Depth.Passage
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

open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
set_option maxHeartbeats 2100000

/-- Only the budget and coloring from the 81-point layer are needed here. -/
structure Frame (z:ℕ→ℤ) (f:ℕ→F):Prop where
  good:Feasible 3 4 12 z
  tint:Tint 3 4 3 z f
  budget:Flow.Budget 3 3 3 4 5 z

theorem pinch (H:Frame z f) (Q:OpenTips 3 f) (V:groupSize 3 4 f A=54)
    (J:∀x<3^4,f x=A→135≤need 4 3 4 z x→(Flow.toll 3 4 z x 4 1+Flow.toll 3 4 z x 4 2=36 ∨
      (5≤Flow.toll 3 4 z x 4 1 ∧ Flow.toll 3 4 z x 4 1≤18 ∧
       5≤Flow.toll 3 4 z x 4 2 ∧ Flow.toll 3 4 z x 4 2≤18)))
    (S:Screened 2 4 (child z i) (f ∘ put i) A r) (R:r≠0)
    (P:PartialPrefix 3 3 4 (child z i) (f ∘ put i) A)
    (G:Gain 2 4 (child (child z i) h) ((f ∘ put i) ∘ put h) A)
    (B₁:∀x<3^3,f (put i x)=A→32≤
      rays (Orchard.bins 3 f (tint 3 4 z) A) i (tint 3 4 z (put i x)) 0):False:=by
  have E:groupSize 3 3 (f ∘ put i) A=18:=Q.level V i
  have F₁:groupSize 3 2 ((f ∘ put i) ∘ put h) A=6:=(Q.down i).level E h
  have L (w:ℕ) (W:w<3^3) (D:(f ∘ put i) w=A):need 3 3 4 (child z i) w≤33:=by
    have :=H.budget.three (put_lt i W)
    have :=Groups.price_step H.good.lip (agree_digit H.tint A) (i:=i) W D 3
    norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reducePow] at *
    omega
  have N:0<groupSize 3 2 ((f ∘ put i) ∘ put h) A:=by omega
  obtain ⟨x,X₀⟩:=card_pos.mp N
  obtain ⟨X₁,C⟩:=mem_filter.mp X₀
  have X:=mem_range.mp X₁
  have Y:=put_lt h X
  have M:=six_fee (Lip.sub (Lip.sub H.good.lip i) h) ((Q.down i).down h) F₁ G 3 X C
  have N₁:=Groups.price_step (Lip.sub H.good.lip i) P (i:=h) X C 3
  have N₂:=Groups.price_step H.good.lip (agree_digit H.tint A) (i:=i) Y C 3
  have N₃:=H.budget.three (put_lt i Y)
  norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reducePow] at N₁ N₂ N₃
  have M₀:=J _ (put_lt i Y) C (by omega)
  have D:matrix f 3 i A+need 4 3 4 z (put i (put h x))≤
      groupSize 3 4 f A+3*need 3 3 4 (child z i) (put h x):=by
    unfold matrix;omega
  have D₁:=price_eq H.good.lip (agree_digit H.tint A) (i:=i) Y C rfl (b:=2) D
    (r:=1) (by decide)
  have D₂:=price_eq H.good.lip (agree_digit H.tint A) (i:=i) Y C rfl (b:=2) D
    (r:=2) (by decide)
  have M₁ {r:F} (R:r≠0):=twenty (r:=r) (Lip.sub H.good.lip i) (Q.down i) E P G (b:=2) L X C R
  have W₁:=(M₁ (r:=1) (by decide)).1
  have W₂:=(M₁ (r:=2) (by decide)).1
  have W₃:=(M₁ R).2 S
  have U₁:=Flow.cap H.good Y (show (1:F)≠0 by decide) i 4
  have U₂:=Flow.cap H.good Y (show (2:F)≠0 by decide) i 4
  have E₁:=B₁ _ Y C
  have E₂:=ray_total 3 f (tint 3 4 z) A i (tint 3 4 z (put i (put h x)))
  have E₃:matrix f 3 i A=18:=E
  norm_num only [Nat.reduceAdd,Nat.reducePow] at D₁ D₂ U₁ U₂ E₂
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;>omega


end Torus.Pencil.Arbor.Depth.Passage
