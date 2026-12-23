import TorusFiveArborBranchRayRimeFour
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

theorem scattered (H:Layer 3 3 6 z f) (Q:OpenTips 3 f) (V:groupSize 3 4 f A=54)
    (G:∀i:F,Deviant (child z i) (f ∘ put i) A 11):False:=by
  let i:F:=0
  let l:F:=1
  let h:F:=2
  have I:i≠l:=by decide
  have J:i≠h:=by decide
  have K:l≠h:=by decide
  have U (r:F) (R:r≠0) (x:ℕ) (X:x<3^3) (C:f (put i x)=A):load 3 3 r (child z i) x≤5:=by
    let B:=A+r*(l-i)
    have O:A≠B:=by simp [B,R,sub_ne_zero.mpr I.symm]
    have Y:A≠B+r*(h-l):=by
      have E:B+r*(h-l)=A+r*(h-i):=by unfold B;ring
      rw [E];simp [R,sub_ne_zero.mpr J.symm]
    apply four (B:=B) H.good H.tint I R (by unfold B;ring) (G l) O _ X C
    intro w W D
    have M:=Peak.limit H.good H.tint R W D
    rw [rays_ext _ I.symm K J,show B+r*(i-l)=A by unfold B;ring,Q.level V i] at M
    have N:4≤matrix f 3 h (B+r*(h-l)):=(G h).minority Y
    simp only [Nat.reducePow,Nat.reduceMul] at M
    omega
  obtain ⟨a,b,c,B,_,_,_,_,E,_⟩:=common (G i)
  have L (x:ℕ) (X:x<3^3) (C:f (put i x)=A):tint 3 3 (child z i) x=B:=by
    obtain ⟨j,u,Y,rfl⟩:=breakdown X
    by_cases D:j=b
    · subst j
      exact stripe_eq (E.trans (((G i).openTips.level (G i).full b).symm)) Y C
    by_contra D₀
    let r:=(B-tint 3 3 (child z i) (put j u))/(b-j)
    have R:r≠0:=div_ne_zero (sub_ne_zero.mpr (Ne.symm D₀)) (sub_ne_zero.mpr (Ne.symm D))
    have Z:tint 3 3 (child z i) (put j u)+r*(b-j)=B:=by
      unfold r
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm D)),add_sub_cancel]
    obtain ⟨e,O,S⟩:=Torus.Pencil.Trio.other D
    have W:=stripe_load (G i).color (i:=j) (A:=A) Y C rfl r
    rw [rays_ext _ D S.symm O.symm,Z,E] at W
    have :=U r R _ X C
    simp only [Nat.reduceAdd] at W
    omega
  apply (G i).different
  intro x X C y Y D
  exact equal_tint (agree_digit (G i).color A _ X C _ Y D) ((L _ Y D).trans (L _ X C).symm)

end Torus.Pencil.Arbor.Depth.BranchRay.Rime
