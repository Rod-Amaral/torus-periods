import TorusFiveArborBranchRayRimePressure
namespace Torus.Pencil.Arbor.Depth.BranchRay.Rime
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

def Narrow (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∀r:F,r≠0 → ∀x<3^3,f x=A→load 3 3 r z x<9

theorem lift (Q:OpenTips 2 f) (H:Feasible 3 3 11 z) (T:Tint 3 3 2 z f)
    (V:groupSize 3 3 f A=18) (P:PartialPrefix 3 3 4 z f A)
    (D:Narrow z f A) (R:Ray 3 3 z f A r) (K₀:r≠0):
    ∃i:F,Gain 2 4 (child z i) (f ∘ put i) A:=by
  obtain ⟨i,l,h,B,I,J,K,Y,U,W⟩:=Q.matched V
  have E:groupSize 3 2 (f ∘ put i) A=6:=Q.level V i
  have X:=Fern.descend H.lip P i
  have L:Fit 1 2 (child z i) (f ∘ put i) A:=fun _ U₀ C _ V₀ G _=>X _ U₀ C _ V₀ G
  have M:Fit 1 3 (child z i) (f ∘ put i) A:=by
    apply L.raise
    intro s R₀ x X₁ C
    have :=matched_load H T I J K Y (by omega) (by omega) R₀ X₁ C
    norm_num only [Nat.reducePow] at this ⊢
    omega
  have N:Fit 1 4 (child z i) (f ∘ put i) A:=by
    apply M.raise
    intro s R₀ x X₁ C
    have :=D s R₀ _ (put_lt i X₁) C
    rw [load_step H.lip] at this
    norm_num only [Nat.reduceAdd,Nat.reducePow] at this ⊢
    omega
  have S:Veil 1 4 (child z i) (f ∘ put i) A:=by
    intro d U₁ V₁
    rcases (show d=2 ∨ d=3 by omega) with rfl|rfl
    · exact Ray.visible (by decide) Q H T i A
    exact ⟨r,K₀,R.down H.lip i⟩
  exact ⟨i,S.full (Q.down i) (H.restrict i) (T.down H.lip i) (by decide) E N⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Rime
