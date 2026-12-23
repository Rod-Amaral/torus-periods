import TorusFiveArborBranchRayFernRipple
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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


theorem toward (H:Feasible 3 5 n z) (T:Tint 3 5 4 z f) (Q:OpenTips 4 f)
    (P:Apart 3 f i A B)
    (U:PartialPrefix 3 4 5 (child z i) (f ∘ put i) A)
    (D:∀r:F,r≠0 → ∀x<3^4,f (put i x)=A → load 4 4 r (child z i) x<18):
    Fit 3 4 (child z i) (f ∘ put i) A:=by
  have K:=H.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have H₁:=H.restrict i
  have T₁:=T.down H.lip i
  apply Fit.join H₁.lip
  intro l
  have V:groupSize 3 3 ((f ∘ put i) ∘ put l) A=18:=(Q.down i).level P.full l
  have H₂:=H₁.restrict l
  have Q₂:=(Q.down i).down l
  have E:PartialPrefix 3 3 5 (child (child z i) l) ((f ∘ put i) ∘ put l) A:=by
    apply Q₂.ripple H₂ (T₁.down H₁.lip l) V (descend H₁.lip U l)
    · intro r R x X C
      have :=D r R _ (put_lt l X) C
      rw [load_step H₁.lip] at this
      norm_num at this ⊢
      omega
    intro h
    have B₁:Reciprocal.Block 3 1 2 (put h) (child (child z i) l) (child (child (child z i) l) h):=
      (Reciprocal.Block.same 3 2 (child (child (child z i) l) h)).prepend H₂.lip
    exact OpenTips.shade (f:=f ∘ put i) (i:=l) (Q.down i) H₁ T₁ B₁ (descend H₂.lip (descend H₁.lip U l) h)
  apply Fit.join H₂.lip
  intro h
  have M:=(Q₂.down h).span (Q₂.level V h)
  have W:=descend H₂.lip E h
  have S:Reciprocal.Block 3 2 2 (put l ∘ put h) (child z i) (child (child (child z i) l) h):=
    ((Reciprocal.Block.same 3 2 (child (child (child z i) l) h)).prepend H₂.lip).prepend H₁.lip
  have F₁:=cascade M W (fun _ R _ X C=>P.null H T Q S R X C)
  exact fun _ X C _ Y P _=>F₁ _ X C _ Y P

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
