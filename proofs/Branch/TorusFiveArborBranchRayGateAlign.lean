import TorusFiveArborBranchRayGatePick
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gate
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

theorem rebase (H:Lip 3 z) (P:PartialPrefix 3 5 4 z f A) (X:x<3^4)
    (C:f (put i x)=A) (Y:y<3^4) (D:f (put i y)=A):
    tint 3 4 z (put i y)=tint 3 4 z (put i x) ↔
      tint 3 3 (child z i) y=tint 3 3 (child z i) x:=by
  have E:=P _ (put_lt i X) C _ (put_lt i Y) D
  have U:(↑(3:ℕ):ℤ)^3∣child z i y-child z i x:=by
    rw [dy H,show 4=3+1 by rfl,pow_succ'] at E
    exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp E
  constructor
  · intro V
    apply Pure.z_tint U
    have T:=equal_tint E V
    rw [dy H,pow_succ'] at T
    exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp T
  intro V
  apply Pure.z_tint E
  rw [dy H,pow_succ']
  exact mul_dvd_mul_left _ (equal_tint U V)

theorem rebase_count (H:Lip 3 z) (P:PartialPrefix 3 5 4 z f A)
    (K:0<stripe 4 f (tint 3 4 z) A i B):
    ∃u:F,stripe 4 f (tint 3 4 z) A i B=
      groupSize 3 4 (mark 3 (child z i) (f ∘ put i) A u) 0:=by
  obtain ⟨x,X,C,D⟩:=stripe_point K
  refine ⟨tint 3 3 (child z i) x,?_⟩
  unfold stripe Fern.band pocket groupSize
  rw [filter_image,card_image_of_injective _ (put_injective i),filter_filter]
  apply congrArg Finset.card
  apply filter_congr
  intro y Y
  rw [Confluence.marked]
  exact and_congr_right (fun E=>by rw [←D];exact rebase H P X C (mem_range.mp Y) E)

theorem part_count (m d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A i B:F):
    matrix (mark d z f A B) m i 0=stripe m f (tint 3 d z) A i B:=by
  unfold stripe Fern.band pocket matrix groupSize
  rw [filter_image,card_image_of_injective _ (put_injective i),filter_filter]
  apply congrArg Finset.card
  apply filter_congr
  intro y _
  exact Confluence.marked _ _ _ _ _ _

structure Bright (z:ℕ→ℤ) (f:ℕ→F) (i A B r:F):Prop where
  grid:Cup 2 4 2 7 z f
  core:Solid 3 3 (f ∘ put i) A
  low:groupSize 3 4 (mark 3 z f A B) 0<groupSize 3 4 f A
  high:groupSize 3 4 f A≤groupSize 3 4 (mark 3 z f A B) 0+13
  light:∀q:F,q≠0→∀x<3^4,f x=A→groupSize 3 4 f A + 3*load 4 3 q z x≤
    groupSize 3 4 (mark 3 z f A B) 0+65
  thin:∀x<3^4,f x=A→load 4 4 r z x≤8

end Torus.Pencil.Arbor.Depth.BranchRay.Gate
