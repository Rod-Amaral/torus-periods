import TorusFiveArborSurveyRows
namespace Torus.Pencil.Arbor.Depth.Survey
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

structure Seat (z:ℕ→ℤ) (g:ℕ→F) (A:F):Prop where
  basin:Basin z g
  large:groupSize 3 3 g A=12
  light:∀r:F,r≠0→∀x<3^3,g x=A →load 3 4 r z x≤4
  cell:Rigid 3 2 5 z g

theorem Firm.seat (G:Firm z g) (D:matrix g 3 i A=12)
    (Q:15≤Matrix.rays (matrix g 3) i A 1) (L:15≤Matrix.rays (matrix g 3) i A 2):
    Seat (child z i) (g ∘ put i) A:=by
  refine ⟨G.basin i,D,?_,G.cell i⟩
  intro r R x X C
  have E:=Peak.limit G.good G.color R X (i:=i) (A:=A) C
  norm_num only [Nat.reducePow] at E
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;>omega

theorem Seat.bound (G:Seat z g A) (R:r≠0) (X:x<3^2) (C:g (put i x)=A):
    load 2 4 r (child z i) x<2:=by
  have K:=G.light _ R _ (put_lt i X) C
  rw [load_step G.basin.good.lip] at K
  omega

theorem Seat.rise (G:Seat z g A) (D:4≤matrix g 2 i A)
    (P:Peak.Both (matrix g 2) i A) (T:PartialPrefix 3 2 4 (child z i) (g ∘ put i) A):
    PartialPrefix 3 2 5 (child z i) (g ∘ put i) A:=by
  obtain ⟨j,J,V⟩:=(G.basin.table (Summit.mixed G.basin) i).2.2 _ D
  have H:=G.basin.good.restrict i
  have K:=G.basin.grow P V
  have F₁:groupSize 3 1 ((g ∘ put i) ∘ put j) A=2:=J
  apply Peak.gather H.lip T K (by omega)
  intro r' R x X C
  rw [F₁];exact G.bound R X (i:=i) C

theorem Seat.pick (G:Seat z g A):
    ∃i:F,4≤matrix g 2 i A ∧ Peak.Both (matrix g 2) i A ∧
        PartialPrefix 3 2 5 (child z i) (g ∘ put i) A:=by
  have U:=Zebra.minimum G.basin
  obtain ⟨i,D,_,P,T⟩:=G.basin.pick (Summit.mixed G.basin) (by omega) (A:=A) (by rw [G.large];decide)
  exact ⟨_,D,P,G.rise D P T⟩

theorem Seat.aligned (G:Seat z g A):PartialPrefix 3 3 5 z g A:=by
  obtain ⟨i,D,_,T⟩:=G.pick
  unfold matrix at D
  exact (G.cell i A T (by omega)).2 (by rw [G.large];omega)

end Torus.Pencil.Arbor.Depth.Survey
