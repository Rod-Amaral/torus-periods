import TorusFiveArborCaravanOccupy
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

theorem projection (H:Feasible 3 3 n z) (T:Tint 3 3 2 z f)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0) (D:B-A=r*(l-i)) (E:C₀-A=r*(h-i))
    (X:0<matrix f 2 h C₀)
    (P:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A)
    (N:o≠e) (L:3≤matrix (f ∘ put i) 1 o A) (V:0<matrix (f ∘ put i) 1 e A):
    ∃x:ℕ,∃q∈Chord.rays 1 r,
      matrix f 2 l B + matrix (f ∘ put i) 1 e A≤3+(arc z x q (box f B l)).card:=by
  rw [←pocket_size f C₀ h] at X
  obtain ⟨x,Y⟩:=card_pos.mp X
  obtain ⟨q,Q,y,Z,A₁,A₂,A₃⟩:=two_slices H T Y J E R P N L V
  have B₁:=join_bound (B:=A) (C₀:=B) H Y J.symm K.symm I ((mem_filter.mp Q).2.trans_ne R)
  have B₂:=join_bound (B:=A) (C₀:=B) H Y J.symm K.symm I ((mem_filter.mp Z).2.trans_ne R)
  obtain ⟨w,W,M⟩:=third (Chord.rays_card 1 r) Q Z A₁
  refine ⟨x,w,W,?_⟩
  have S:matrix f 2 l B≤∑v∈Chord.rays 1 r,(arc z x v (box f B l)).card:=
    (visible (B:=B) (r:=r) T Y K.symm (by linear_combination D-E)).trans
      (sum_le_sum_of_subset (filter_subset _ _))
  rw [M] at S
  omega

theorem force (H:Feasible 3 3 n z) (T:Tint 3 3 2 z f)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0) (D:B-A=r*(l-i)) (E:C₀-A=r*(h-i))
    (X:0<matrix f 2 h C₀)
    (P:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A)
    (N:o≠e) (L:3≤matrix (f ∘ put i) 1 o A) (V:0<matrix (f ∘ put i) 1 e A)
    (K₁:0<k) (U:k≤3) (Y:12<matrix f 2 i A + matrix f 2 h C₀ + 3*k)
    (Z:3+k≤matrix f 2 l B + matrix (f ∘ put i) 1 e A):
    ∃u:F,k≤matrix (f ∘ put l) 1 u B:=by
  obtain ⟨x,q,Q,G⟩:=projection H T I J K R D E X P N L V
  exact thick (x:=x) H T (mem_filter.mp Q).2 R I J K D E K₁ U Y (by omega)

end Torus.Pencil.Arbor.Depth.Caravan
