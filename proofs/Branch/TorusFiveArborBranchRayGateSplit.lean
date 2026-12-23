import TorusFiveArborBranchRayGlassLift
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

theorem split (T:PartialPrefix 3 (m+1) d z f A) (I:i≠l) (J:i≠h) (K:l≠h)
    (W:∀x<3^(m+1),f x=A → load (m+1) d r z x≤q) (B:F):
    let M:=stripe m f (tint 3 d z) A
    Cap3 q (M i B) (M l (B+r*(l-i))) (M h (B+r*(h-i))):=by
  intro M
  have U (i B:F) (P:0<M i B):Matrix.rays M i B r≤q:=by
    obtain ⟨x,X,C,D⟩:=stripe_point P
    exact (stripe_cost T X C D r).trans (W _ (put_lt i X) C)
  refine ⟨?_,?_,?_⟩
  · intro P
    rw [←rays_ext M I J K]
    exact U _ _ P
  · intro P
    have :=U _ _ P
    rw [rays_ext M I.symm K J,show B+r*(l-i)+r*(i-l)=B by ring,
      show B+r*(l-i)+r*(h-l)=B+r*(h-i) by ring] at this
    exact this
  intro P
  have :=U _ _ P
  rw [rays_ext M J.symm K.symm I,show B+r*(h-i)+r*(i-h)=B by ring,
    show B+r*(h-i)+r*(l-h)=B+r*(l-i) by ring] at this
  exact this


theorem full (X:2*q<a₁+a₂+a₃) (Y:q<b₁+b₂+b₃) (Z:q<c₁+c₂+c₃)
    (J:3*q<(b₁+b₂+b₃)+(c₁+c₂+c₃))
    (L₁:Cap3 q a₁ b₁ c₁) (L₂:Cap3 q a₂ b₂ c₂) (L₃:Cap3 q a₃ b₃ c₃):
    a₁=a₁+a₂+a₃ ∨ a₂=a₁+a₂+a₃ ∨ a₃=a₁+a₂+a₃:=by
  unfold Cap3 at *
  by_cases P:a₁=0
  · omega
  by_cases Q:a₂=0
  · omega
  by_cases R:a₃=0 <;> omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gate
