import TorusFiveArborBranchRayIsleWeight
namespace Torus.Pencil.Arbor.Depth.BranchRay.Isle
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
open Torus.Pencil.Arbor.Depth.BranchRay.Inlet

theorem order (G:Layer 3 3 6 z f) :
    OpenTips 3 f ∨ ∃A:F,75≤groupSize 3 4 f A:=by
  by_cases W:Orchard.Mixed 3 f
  · left
    intro V
    obtain ⟨i,V⟩:=slice_down V
    obtain ⟨h,V⟩:=slice_down V
    obtain ⟨o,x,_,V⟩:=slice_down V
    let g:=((f ∘ put i) ∘ put h) ∘ put o
    have D:Solid 3 1 g (g x):=fun y Y=>V y Y (by simp)
    exact Frostline.clear G W i h ⟨g x,o,(full_size D).ge⟩
  unfold Orchard.Mixed at W
  push Not at W
  obtain ⟨i,u,S⟩:=W
  exact .inr ⟨u,Inlet.large G S⟩

theorem partition729 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g):
    OpenTips 4 g ∨ ∃l u:F,75≤matrix g 4 l u:=by
  by_cases W:∃l u:F,75≤matrix g 4 l u
  · exact .inr W
  left
  intro V
  obtain ⟨l,V⟩:=slice_down V
  rcases Isle.order (Horizon.site H T S Q l) with D|⟨u,K⟩
  · exact D V
  exact W ⟨l,u,K⟩

theorem exceptional (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (L:¬OpenTips 4 g):
    711≤groupSize 3 6 f A ∧ ∀l B:F,i≠l → A≠B → matrix f 5 l B≤9:=by
  obtain ⟨h,u,K⟩:=(partition729 H T S Q).resolve_left L
  exact ⟨Isle.mass711 H T S Q K,fun _ _ I U=>Isle.limit729 H T S Q K I U⟩

theorem mixed (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (L:groupSize 3 6 f A<711):
    OpenTips 4 g ∧ ∀u:F,0<groupSize 3 5 g u:=by
  have K:OpenTips 4 g:=by
    by_contra O
    exact L.not_ge (exceptional H T S Q O).1
  refine ⟨K,fun u=>?_⟩
  obtain ⟨v,w,X,Y,Z⟩:∃v w:F,u≠v ∧ u≠w ∧ v≠w:=
    ⟨u+1,u-1,(show ∀A:F,A≠A+1 ∧ A≠A-1 ∧ A+1≠A-1 by decide) u⟩
  exact Fern.tricolor Z X.symm Y.symm (Gale.no_binary H T S Q K · Z)
end Torus.Pencil.Arbor.Depth.BranchRay.Isle
