import TorusFiveArborBranchRayRimeMeet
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

theorem deviant (H:Layer 3 3 6 z f) (Q:OpenTips 3 f) (V:groupSize 3 4 f A=54)
    (D:¬PartialPrefix 3 3 4 (child z i) (f ∘ put i) A):Deviant (child z i) (f ∘ put i) A 11:=by
  obtain ⟨r,R,M⟩:=Ray.visible (by decide) Q H.good H.tint i A
  have E:=H.tint.down H.good.lip i
  exact ⟨H.good.restrict i,E,Q.down i,Q.level V i,⟨r,R,M.screen (agree_digit E A)⟩,D⟩

theorem reach (H:Layer 3 3 6 z f) (Q:OpenTips 3 f) (V:groupSize 3 4 f A=54)
    (S:Ray 4 4 z f A r) (R:r≠0)
    (P:PartialPrefix 3 3 4 (child z i) (f ∘ put i) A)
    (X:x<3^3) (C:f (put i x)=A):32≤
      rays (Orchard.bins 3 f (tint 3 4 z) A) i (tint 3 4 z (put i x)) 0:=by
  have L (l:F):∃B:F,16≤stripe 3 f (tint 3 4 z) A l B:=by
    by_cases U:PartialPrefix 3 3 4 (child z l) (f ∘ put l) A
    · have M:matrix f 3 l A=18:=Q.level V l
      obtain ⟨B,W⟩:=stripe_whole H.good.lip U (by omega)
      exact ⟨B,by omega⟩
    exact (common_chunk (deviant H Q V U)).stripe H.good.lip (by decide)
  choose φ M using L
  have K:=agree_digit H.tint A
  have E:=unite (S.screen K) R H.good K φ (fun i=>by have:=M i;omega)
    (fun i l _=>by have:=M i;have:=M l;omega)
  obtain ⟨u,Y,D,N⟩:=stripe_point (lt_of_lt_of_le (by decide:0<16) (M i))
  have U₁:φ i=tint 3 4 z (put i x):=N.symm.trans (pin H.good.lip K P X C _ Y D)
  rw [←U₁,Matrix.rays,add_zero,sub_zero,←as_bin,←as_bin]
  have V₁:=M (i+1);have V₂:=M (i-1)
  rw [←E i (i+1)] at V₁
  rw [←E i (i-1)] at V₂
  exact Nat.add_le_add V₁ V₂

theorem finish (H:Layer 3 3 6 z f) (Q:OpenTips 3 f) (V:groupSize 3 4 f A=54)
    (J:∀x<3^4,f x=A→135≤need 4 3 4 z x→Flow.toll 3 4 z x 4 1+Flow.toll 3 4 z x 4 2=36)
    (S:Ray 4 4 z f A r) (R:r≠0)
    (P:PartialPrefix 3 3 4 (child z i) (f ∘ put i) A)
    (Z:Narrow (child z i) (f ∘ put i) A):False:=by
  obtain ⟨e,O,W⟩:=Ray.visible (by decide) Q H.good H.tint i A
  obtain ⟨h,G⟩:=lift (Q.down i) (H.good.restrict i) (H.tint.down H.good.lip i)
    (Q.level V i) P Z W O
  exact endgame H Q V J ((S.down H.good.lip i).screen P) R P G (fun _=>reach H Q V S R P)

end Torus.Pencil.Arbor.Depth.BranchRay.Rime
