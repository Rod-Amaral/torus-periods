import TorusFiveArborBranchRayInletFacing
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

theorem large (G:Layer 3 3 6 z f) (S:Solid 3 3 (f ∘ put i) A):75≤groupSize 3 4 f A:=by
  have K:Cup 2 3 3 5 z f:=⟨G.good,G.tint,G.budget⟩
  rcases Inlet.split K S with E|E
  · obtain ⟨l,h,I,J,M⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
      ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
    obtain ⟨Q,V⟩:=cards K S E I
    have X:=(cards K S E J).2
    have D:=sum_total f 3 A I J M
    have Z:matrix f 3 i A=27:=full_size S
    have L₁:matrix f 3 l A=18 ∧ matrix f 3 h A=18:=by
      norm_num only [Nat.reducePow,Nat.reduceAdd] at D
      omega
    have W:∀u:F,Beyond 3 3 f l u:=by
      intro u
      by_contra L
      have P:Solid 3 3 (f ∘ put h) u:=by
        unfold Beyond at L
        push Not at L
        exact fun _ Y=>L _ M.symm _ Y
      have N:matrix f 3 h u=27:=full_size P
      by_cases U:A=u
      · rw [←U,L₁.2] at N;contradiction
      have :=Inlet.nine K S E J U
      omega
    exfalso
    apply crowded G W Q
    intro u
    by_cases U:A=u
    · exact .inr (U ▸ L₁.1)
    have :=Inlet.nine K S E I U
    omega
  exact E

theorem gap (G:Layer 3 3 6 z f) (A:F):groupSize 3 4 f A≤54 ∨ 75≤groupSize 3 4 f A:=by
  by_cases W:Orchard.Mixed 3 f
  · left
    rw [matrix_sum,sumcol]
    have :=Landing.all18 G W 0 A
    have :=Landing.all18 G W 1 A
    have :=Landing.all18 G W 2 A
    omega
  unfold Orchard.Mixed at W
  push Not at W
  obtain ⟨i,B,S⟩:=W
  have E:=Inlet.large G S
  by_cases U:A=B
  · subst B;exact .inr E
  obtain ⟨C,V,Y⟩:=Torus.Pencil.Trio.other U
  have :=label_total f 4 U Y.symm V.symm
  omega

theorem gap729 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g) (l u:F):
    matrix g 4 l u≤54 ∨ 75≤matrix g 4 l u:=Inlet.gap (Horizon.site H T S Q l) u
end Torus.Pencil.Arbor.Depth.BranchRay.Inlet
