import TorusFiveArborCaravanModes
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
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 32000000

theorem exclude (G:Layer 2 (b+1) D z f) (W:Orchard.Mixed 2 f)
    (Q:∀A:F,groupSize 3 3 f A≤13) (X:∀u:F,Restriction f u)
    (i:F) (Y:∃A o:F,3≤matrix (f ∘ put i) 1 o A):False:=by
  obtain ⟨A,o,S,M⟩:=(get_nine G W i).2.2.2 Y
  rw [sum_nine] at M
  have K:=get_verdict G W Q
  have U:=K.2 i A (by rcases M with ⟨L,_⟩|⟨L,_⟩ <;>omega)
  have V:=U.2 (no_cross G W S)
  have Z:Solid 3 1 ((f ∘ put i) ∘ put o) A:=enough S
  have P:=G.charge W Z U.1
  change 3*fuel (matrix (f ∘ put i) 1) A o + _ ≤ _ at P
  rcases M with ⟨B,L⟩|⟨B,L⟩
  · have R:few (matrix f 2) i A:=fun W H=>X A i o H W Z
    obtain ⟨C,N⟩:=V.2 B R
    rcases L with L|L
    · omega
    exact N (use_six G W S U.1 B L X)
  obtain ⟨C,N⟩:=V.1 B
  rcases L with L|⟨L,E⟩
  · omega
  exact N (use_five G W S U.1 B L E)

theorem layer729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (W:Mixed9 f)
    (i l h:F):Layer 2 4 6 (child (child (child z i) l) h) (((f ∘ put i) ∘ put l) ∘ put h):=by
  have P (j v:F):Orchard.Mixed 3 ((f ∘ put j) ∘ put v):=grown (W j v)
  have V (j:F):Orchard.Mixed 4 (f ∘ put j):=grown (P j)
  exact (((plant H T).down (grown V) i).down (V i) l).down (P i l) h

theorem wide729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (W:Mixed9 f)
    (Q:∀i l h A:F,groupSize 3 3 (((f ∘ put i) ∘ put l) ∘ put h) A≤13):Broad f:=by
  intro i l h A
  rw [matrix_sum]
  exact (get_verdict (layer729 H T W i l h) (W i l h) (Q i l h)).1 A

end Torus.Pencil.Arbor.Depth.Caravan
