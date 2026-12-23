import TorusFiveArborOrchardArray
namespace Torus.Pencil.Arbor.Depth.Orchard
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

def rotate (M:F→F→ℕ) (i A j B:F):ℕ:=M (i+j) (A+B)

theorem rotated (H:Cost M) (i A:F):Cost (rotate M i A):=by
  intro l B D
  have E:=H (i+l) (A+B) D
  have J:sumcol (rotate M i A) B=sumcol M (A+B):=by
    simp only [sumcol,rotate]
    rcases Torus.Pencil.Trio.cases3 i with rfl|rfl|rfl
    · simp
    · rw [show (1:F)+0=1 by decide,show (1:F)+1=2 by decide,show (1:F)+2=0 by decide]
      omega
    rw [show (2:F)+0=2 by decide,show (2:F)+1=0 by decide,show (2:F)+2=1 by decide]
    omega
  rw [J]
  simpa only [Matrix.rays,rotate,add_assoc,add_sub_assoc] using E

theorem admissible {M:F→ℕ} (H:∀u:F,M u<9) (Q:M 0+M 1+M 2=9):
    Zebra.code M∈catalog ∧ (7≤M 0 → Zebra.code M∈starts):=
  rows _ (List.mem_range.mpr (H 0)) _ (List.mem_range.mpr (H 1)) _
    (List.mem_range.mpr (H 2)) Q

theorem apply_table (H:Cost M) (P:∀i A:F,M i A<9) (K:∀i:F,M i 0+M i 1+M i 2=9)
    (Q:7≤M 0 0):Remains M:=by
  have E:Survey.sample (Zebra.code (M 0)) (Zebra.code (M 1)) (Zebra.code (M 2))=M:=by
    funext j u
    rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl <;>
      simp [Survey.sample,decode _ (K _),show (2:F)≠0 by decide,show (2:F)≠1 by decide]
  have F₁:=finite _ ((admissible (P 0) (K 0)).2 Q) _ (admissible (P 1) (K 1)).1 _
    (admissible (P 2) (K 2)).1
  rw [E] at F₁
  exact F₁ H

end Torus.Pencil.Arbor.Depth.Orchard
