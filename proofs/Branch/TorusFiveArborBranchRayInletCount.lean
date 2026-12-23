import TorusFiveArborBranchRayInletLimit
namespace Torus.Pencil.Arbor.Depth.BranchRay.Inlet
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
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor
open Torus.Pencil.Arbor.Depth.BranchRay.Haven
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Horizon

theorem three (G:Cup 2 3 3 5 z f)
    (S:Solid 3 3 (f ∘ put i) A) (R:r≠0) (N:groupSize 3 4 f A≠63):
    Matrix.rays (matrix f 3) i A r≤3:=by
  have I:i≠i+1:=by simp
  have J:i≠i-1:=Ne.symm (by simp)
  have K:i+1≠i-1:=(show ∀i:F,i+1≠i-1 by decide) _
  have E:A≠A+r:=by simpa using R
  have F₁:A≠A-r:=Ne.symm (by simpa using R)
  have W:A+r≠A-r:=(show ∀x r:F,r≠0→x+r≠x-r by decide) _ _ R
  rw [Matrix.rays]
  by_cases L:0<matrix f 3 (i+1) (A+r)
  · have X:=G.single (by decide) S I E F₁ W L J K
    norm_num only [Nat.reduceAdd] at X
    have :=Inlet.limit G S I E
    omega
  have :=Inlet.limit G S J F₁
  omega

theorem split (G:Cup 2 3 3 5 z f) (S:Solid 3 3 (f ∘ put i) A):
    groupSize 3 4 f A=63 ∨ 75≤groupSize 3 4 f A:=by
  by_cases N:groupSize 3 4 f A=63
  · exact .inl N
  right
  have I:i≠i+1:=by simp
  have J:i≠i-1:=Ne.symm (by simp)
  have K:i+1≠i-1:=(show ∀i:F,i+1≠i-1 by decide) _
  have D:=three G S one_ne_zero N
  have E:=three G S (by decide:(-1:F)≠0) N
  have X:=charges f A 3 I J K
  have Z:matrix f 3 i A=27:=full_size S
  rw [sum_total _ _ _ I J K]
  omega

theorem count729 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (Z:Solid 3 3 ((g ∘ put l) ∘ put h) U₀):
    matrix g 4 l U₀=63 ∨ 75≤matrix g 4 l U₀:=by
  have D:=Horizon.site H T S Q l
  exact Inlet.split (z:=localz z i l) (f:=g ∘ put l) ⟨D.good,D.tint,D.budget⟩ Z
end Torus.Pencil.Arbor.Depth.BranchRay.Inlet
