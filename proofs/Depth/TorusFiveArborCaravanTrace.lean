import TorusFiveArborCaravanSlice
namespace Torus.Pencil.Arbor.Depth.Caravan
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

noncomputable def traceSet (z:ℕ→ℤ) (x q:ℕ) (f:ℕ→F) (B l:F):Finset ℕ:=
  (range (3^2)).filter fun y=>f (put l y)=B ∧ Chord.Near 2 2 q z x (put l y)

theorem trace_size (z:ℕ→ℤ) (x q:ℕ) (f:ℕ→F) (B l:F):
    (traceSet z x q f B l).card=(arc z x q (box f B l)).card:=by
  rw [←card_image_of_injective _ (Sector.put_injective l)]
  congr 1
  ext u
  constructor
  · intro U
    obtain ⟨y,Y,rfl⟩:=mem_image.mp U
    obtain ⟨Y,C,P⟩:=mem_filter.mp Y
    exact mem_filter.mpr ⟨enter (mem_range.mp Y) C,P⟩
  intro U
  obtain ⟨K,L⟩:=mem_filter.mp U
  obtain ⟨y,Y,C,rfl⟩:=leave K
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr Y,C,L⟩,rfl⟩

theorem trace_load (H:Feasible 3 3 n z) (Q:(q:F)=r) (K:U₁⊆traceSet z x q f B l) (Y:y∈U₁):
    (U₁.filter (fun v:ℕ=>(y:F)≠v)).card≤load 2 2 r (child z l) y:=by
  let V:=U₁.filter (fun v:ℕ=>(y:F)≠v)
  calc
    _ = ∑_∈V,1:=by simp [V]
    _ ≤ ∑v∈V,wt 2 2 r ((v:ℤ)-y) (child z l v - child z l y):=by
      refine sum_le_sum ?_
      intro v W
      obtain ⟨Z,J⟩:=mem_filter.mp W
      exact impact H Q (mem_filter.mp (K Y)).2.2 (mem_filter.mp (K Z)).2.2 J
    _ ≤ _:=sum_le_sum_of_subset (Subset.trans (filter_subset _ _) (Subset.trans K (filter_subset _ _)))

theorem uniform (L:0<U₁.card) (K:U₁.card≤3)
    (P:∀y∈U₁,(U₁.filter (fun v:ℕ=>(y:F)≠v)).card+2≤U₁.card):
    ∃o:F,∀y∈U₁,(y:F)=o:=by
  let V (y:ℕ):=U₁.filter (fun v:ℕ=>(y:F)=v)
  have size (y:ℕ) (Y:y∈U₁):2≤(V y).card:=by
    have :=P y Y
    have U:(V y).card+(U₁.filter (fun v:ℕ=>(y:F)≠v)).card=U₁.card:=
      card_filter_add_card_filter_not _
    omega
  obtain ⟨y,Y⟩:=card_pos.mp L
  refine ⟨y,fun v W=>?_⟩
  by_contra C
  have D:Disjoint (V y) (V v):=disjoint_left.mpr fun w Q R=>
    C ((mem_filter.mp R).2.trans (mem_filter.mp Q).2.symm)
  have U:(V y ∪ V v).card≤U₁.card:=card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint D] at U
  have :=size y Y
  have :=size v W
  omega

end Torus.Pencil.Arbor.Depth.Caravan
