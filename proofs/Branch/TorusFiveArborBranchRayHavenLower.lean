import TorusFiveArborBranchRayHavenPrice
namespace Torus.Pencil.Arbor.Depth.BranchRay.Haven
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

theorem lower (H:Feasible 3 3 11 z) (T:Tint 3 3 3 z f)
    (Q:FlatView 3 3 3 q 2 z) (R:(q:F)≠0)
    (S:∀i:F,∃v:ℕ,(v:F)≠0 ∧ FlatView 3 2 2 v 2 (child z i))
    (Z:∀A:F,¬Solid 3 3 f A) (L:∀x<3^3,need 3 3 4 z x≤32):False:=by
  obtain ⟨A,B,U,V⟩:=repeat_rows H T Q R S
  by_cases N:A=B
  · subst B
    have X:Solid 3 3 f A:=by
      apply Groups.enough
      rw [matrix_sum,sumcol,U,U,U]
      simp [Pure.count]
    exact Z A X
  have D (r:F) (P:r≠0) (x:ℕ) (X:x<3^2) (C:(f ∘ put (0:F)) x=A):load 2 3 r (child z 0) x<3^1:=
    small H T N U (by decide) 0 P X C
  have E:=T.down H.lip 0
  obtain ⟨x,X,C,Y⟩:=Haven.pair (H.restrict 0) E N (V 0) D
    (Haven.screen H.lip Q (agree_digit E A)) R
  have K:=Groups.price_step H.lip (agree_digit T A) (i:=0) X C 3
  have W:groupSize 3 2 (f ∘ put (0:F)) A=6:=by
    change matrix f 2 0 A=6
    rw [U]
    simp [Pure.count,Ne.symm N]
  have F₁:groupSize 3 3 f A=18:=by rw [matrix_sum,sumcol,U,U,U];simp [Pure.count,Ne.symm N]
  have :=L _ (put_lt (0:F) X)
  norm_num only [Nat.reduceAdd] at K
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Haven
