import TorusFiveArborSurveyBills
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

def menu:List ℕ:=[31212,60912,61209,90612,91206,120312,120609,120906,121203]

theorem Firm.lohi (G:Firm z g) (i:F):Zebra.top (matrix g 3 i)=12:=by
  have K:=Zebra.minimum (G.basin i)
  simp only [High,Zebra.col] at K
  have L:=G.localSize i 0
  have M:=G.localSize i 1
  have N:=G.localSize i 2
  unfold Zebra.top
  omega

theorem Firm.code (G:Firm z g) (i:F):Zebra.code (matrix g 3 i)∈menu:=by
  have Q:=G.lohi i
  have K:matrix g 3 i 0+matrix g 3 i 1+matrix g 3 i 2=27:=col_sum _ _
  have L:=G.localSize i 0
  have M:=G.localSize i 1
  have N:=G.localSize i 2
  unfold Zebra.top at Q
  simp only [Zebra.code,menu,List.mem_cons,List.not_mem_nil,or_false]
  omega

abbrev Fee (M:F→F→ℕ) (i:F):Prop:=
  (4≤Zebra.lo (M i) → ∃u:F,M i u=12 ∧
    (Matrix.rays M i u 1<15 ∨ Matrix.rays M i u 2<15)) ∧
  (∀u:F,M i u=12 → 15≤Matrix.rays M i u 1 → 15≤Matrix.rays M i u 2 →
    36≤sumcol M u ∧ Zebra.peak M i 1+Zebra.peak M i 2≤42)

theorem Firm.fee (G:Firm z g) (i:F):Fee (matrix g 3) i:=by
  refine ⟨?_,fun _ D Q L=>G.paid D Q L⟩
  intro K
  have L:High (matrix (g ∘ put i) 2)≤12:=by simp only [High,Zebra.col];exact (G.lohi i).le
  have Q:4≤Low (matrix (g ∘ put i) 2):=by simp only [Low,Zebra.col];exact K
  obtain ⟨u,D,W⟩:=Zebra.change (G.basin i) Q L
  rw [Zebra.col] at D
  refine ⟨u,D,?_⟩
  by_contra! P
  exact W (G.seat D P.1 P.2).aligned

end Torus.Pencil.Arbor.Depth.Survey
