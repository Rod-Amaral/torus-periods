import TorusFiveArborPillarDrop
namespace Torus.Pencil.Arbor.Depth.Pillar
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

theorem vary (W:Orchard.Mixed m f):¬ConstantClass (m+1) 1 f:=by
  intro K
  obtain ⟨i,x,_,P⟩:=slice_down K
  exact W i ((f ∘ put i) x) (fun y Y=>P y Y (by simp))

theorem absent27 (G:Node 4 z f A B) (U:Flow.Budget 3 4 2 5 5 z)
    (W:Orchard.Mixed 4 f) (i l:F) (S:Solid 3 3 ((f ∘ put i) ∘ put l) A):False:=by
  have C:=G.down (fun h=>W.upper h A) i
  obtain ⟨y,Y,K⟩:=Rim.available81_B G (vary W) i
  obtain ⟨h,x,X,rfl⟩:=breakdown Y
  have L:h≠l:=by
    rintro rfl
    exact G.ne ((S _ X).symm.trans K)
  have V:=U.down G.good (prefix_tint G.tint) i
  exact Rim.collapse (i:=l) (l:=h) (x:=x) ⟨C,S,L,X,K,V⟩ (Rim.outside81 G (vary W) i)

theorem rows27 (G:Node 4 z f A B) (J:Node 4 z f B A) (U:Flow.Budget 3 4 2 5 5 z)
    (W:Orchard.Mixed 4 f) (i:F):Orchard.Mixed 3 (f ∘ put i):=by
  intro l E S
  have Y:0<3^3:=by decide
  rcases G.binary _ (put_lt i (put_lt l Y)) with K|K
  · rw [show E=A from (S _ Y).symm.trans K] at S
    exact absent27 G U W i l S
  rw [show E=B from (S _ Y).symm.trans K] at S
  exact absent27 J U W i l S

theorem absent9 (G:Node 3 z f A B)
    (W:Orchard.Mixed 3 f) (i l:F) (S:Solid 3 2 ((f ∘ put i) ∘ put l) A):False:=by
  have C:=G.down (fun h=>W.upper h A) i
  obtain ⟨y,Y,K⟩:=Pure.available_B G (vary W) i
  obtain ⟨h,x,X,rfl⟩:=breakdown Y
  have L:h≠l:=by
    rintro rfl
    exact G.ne ((S _ X).symm.trans K)
  exact Pure.reject C S L X K (Pure.outside G (vary W) i)

theorem rows9 (G:Node 3 z f A B) (J:Node 3 z f B A)
    (W:Orchard.Mixed 3 f) (i:F):Orchard.Mixed 2 (f ∘ put i):=by
  intro l E S
  have Y:0<3^2:=by decide
  rcases G.binary _ (put_lt i (put_lt l Y)) with K|K
  · rw [show E=A from (S _ Y).symm.trans K] at S
    exact absent9 G W i l S
  rw [show E=B from (S _ Y).symm.trans K] at S
  exact absent9 J W i l S

end Torus.Pencil.Arbor.Depth.Pillar
