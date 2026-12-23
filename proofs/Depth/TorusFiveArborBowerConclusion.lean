import TorusFiveArborBowerTwin
namespace Torus.Pencil.Arbor.Depth.Bower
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
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.Survey
open Torus.Pencil.Arbor.Depth.Screen
open Torus.Pencil.Arbor.Depth.BranchRay.Vale
open Torus.Pencil.Arbor.Depth.BranchRay.Prism
open Zebra (pocket pocket_info pocket_size track)
variable {C₀: F} {j₀ D₀ : ℕ}
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

variable {E:F→ℕ}
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Jetty
variable {N₀ T₀ K₀ B₀:ℕ}
open Torus.Pencil.Arbor.Depth.Spire
open Torus.Pencil.Arbor.Depth.Chord
variable {U₁ U₂ U₃ : Finset ℕ} {a₀ b₀ p₀:F}
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 32000000
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Pillar
open Torus.Pencil.Arbor.Depth.Shoal
variable {b₁' b₂' t₁ t₂: F} {u₄:ℤ}
open Torus.Pencil.Arbor.Depth.Shuttle
open Torus.Pencil.Arbor.Depth.BranchRay.Fern

structure Arrangement (z:ℕ→ℤ) (f:ℕ→F) (A B C₀ i h l:F) (x y:ℕ):Prop where
  node:Shell z f A B
  other:A≠C₀
  diff:B≠C₀
  left:Solid 3 3 (f ∘ put i) A
  right:Solid 3 3 (f ∘ put h) A
  sep:h≠i
  fst:l≠i
  snd:l≠h
  bx:x<27
  byy:y<27
  col:f (put l x)=B
  alt:f (put l y)=C₀
  budget:Flow.Budget 3 3 3 4 5 z

theorem prepare (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 3 (((f ∘ put i) ∘ put l) ∘ put h) A):
    ∃o e:F,∃x y:ℕ,Arrangement (child (child z i) l) ((f ∘ put i) ∘ put l)
      A (A+1) (A-1) h o e x y:=by
  have G:=site81 H T i l
  have V (u:F):0<groupSize 3 4 ((f ∘ put i) ∘ put l) u:=see_all H T S u
  obtain ⟨o,O,J⟩:=twin G.good G.tint S V
  have N:A≠A+1:=by simp
  have M:A≠A-1:=(show ∀a:F,a≠a-1 by decide) A
  obtain ⟨e,E,D,x,X,L⟩:=third_witness S J (V _) N
  obtain ⟨u,F₀,I,y,Y,P⟩:=third_witness S J (V _) M
  have Q:u=e:=(show ∀u e h o:F,o≠h→u≠h→u≠o→e≠h→e≠o→u=e by decide)
    _ _ _ _ O F₀ I E D
  subst u
  have K:54≤matrix (f ∘ put i) 4 l A:=by
    rcases dilemma G.good G.tint S with R|R|R
    · exact R
    · exact ((V _).ne' R).elim
    exact ((V _).ne' R).elim
  exact ⟨o,e,x,y,local_shell H T N (large_busy H T K),M,
    (show ∀a:F,a+1≠a-1 by decide) A,S,J,O,E,D,X,Y,L,P,G.budget⟩

end Torus.Pencil.Arbor.Depth.Bower
