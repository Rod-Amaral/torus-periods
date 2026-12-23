import TorusFiveArborBranchRayForestPrices
namespace Torus.Pencil.Arbor.Depth.BranchRay.Forest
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

structure Panel5 (z:ℕ→ℤ) (f:ℕ→F):Prop where
  good:Feasible 3 5 13 z
  tint:Tint 3 5 3 z f
  budget:Flow.Budget 3 4 3 4 7 z
  mixed:∀i:F,Orchard.Mixed 3 (f ∘ put i)

theorem Panel5.stage (G:Panel5 z f) (i:F):Ferry.Stage (child z i) (f ∘ put i):=
  ⟨G.good.restrict i,G.tint.down G.good.lip i,G.budget.down G.good (prefix_tint G.tint) i⟩

theorem Panel5.bound (G:Panel5 z f) (i A:F):matrix f 4 i A≤54:=by
  have E:=(G.stage i).all18 (G.mixed i)
  unfold matrix at *
  rw [row_sum (i:=0) 3 (f ∘ put i) A zero_ne_one]
  have :=E 0 A
  have :=E (0+1) A
  have :=E (0-1) A
  omega

theorem Panel5.pay (G:Panel5 z f) (I:i≠l) (J:i≠h) (K:l≠h)
    (Q:∃x<3^4,f (put i x)=A ∧ j≤need 4 3 4 (child z i) x):
    matrix f 4 l A+matrix f 4 h A+3*j≤567:=by
  obtain ⟨x,X,D,E⟩:=Q
  have V:=Groups.price_step G.good.lip (agree_digit G.tint A) (i:=i) X D 3
  have P:=G.budget.three (put_lt i X)
  rw [sum_total f 4 A I J K] at V
  unfold matrix at *
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  omega

theorem Panel5.room (G:Panel5 z f)
    (Q:∀r:F,r≠0→j≤Matrix.rays (matrix f 4) i A r) (L:81<j+3*(q+1)):
    Roomy 4 3 q (child z i) (f ∘ put i) A:=by
  intro r R x X C
  have E:=Peak.limit G.good G.tint R (i:=i) (A:=A) X C
  have :=Q r R
  norm_num only [Nat.reducePow] at E
  omega

theorem Panel5.first (G:Panel5 z f) (P:Pattern (f ∘ put i) o A B C)
    (I:i≠l) (J:i≠h) (K:l≠h) (Q:busy (matrix f 4) i A):
    matrix f 4 l A+matrix f 4 h A=0:=by
  have L:Roomy 4 3 26 (child z i) (f ∘ put i) A:=
    G.room (j:=1) (fun _ R=>Peak.positive Q R) (by decide)
  have :=G.pay I J K (j:=189) (A:=A) (first81 (G.stage i) (G.mixed i) P L)
  omega

theorem Panel5.second (G:Panel5 z f) (P:Pattern (f ∘ put i) o A B C)
    (I:i≠l) (J:i≠h) (K:l≠h)
    (Q:∀r:F,r≠0→28≤Matrix.rays (matrix f 4) i B r):
    matrix f 4 l B+matrix f 4 h B≤45:=by
  have L:Roomy 4 3 17 (child z i) (f ∘ put i) B:=G.room Q (by decide)
  have :=G.pay I J K (j:=174) (A:=B) (second81 (G.stage i) (G.mixed i) P L)
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Forest
