import TorusFiveArborSpireRise
namespace Torus.Pencil.Arbor.Depth.Spire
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

def Dense (m k:ℕ) (f:ℕ→F):Prop:=∀A:F,k≤groupSize 3 m f A

theorem plenty (V:∀i:F,Dense m k (f ∘ put i)):Dense (m+1) (3*k) f:=by
  intro A
  rw [row_sum (i:=0) m f A zero_ne_one]
  have :=V 0 A
  have :=V (0+1) A
  have :=V (0-1) A
  omega

theorem plenty_mixed (V:∀i:F,Dense m (k+1) (f ∘ put i)):Orchard.Mixed m f:=by
  intro i A S
  obtain ⟨x,X⟩:=card_pos.mp (lt_of_lt_of_le (Nat.succ_pos k) (V i (A+1)))
  obtain ⟨X,C⟩:=mem_filter.mp X
  have :=(S _ (mem_range.mp X)).symm.trans C
  simp at this

theorem plenty_both (V:∀i:F,Dense m (k+1) (f ∘ put i)) (i A:F):
    Peak.Both (matrix f m) i A:=by
  have H (r:F):0<Matrix.rays (matrix f m) i A r:=
    lt_of_lt_of_le ((Nat.succ_pos k).trans_le (V (i+1) (A+r))) (Nat.le_add_right _ _)
  exact ⟨H 1,H 2⟩

def Broad (f:ℕ→F):Prop:=∀i l h:F,Dense 3 2 (((f ∘ put i) ∘ put l) ∘ put h)

theorem Broad.inner (V:Broad f) (i l:F):Dense 4 6 ((f ∘ put i) ∘ put l):=plenty (V i l)

theorem Broad.outer (V:Broad f) (i:F):Dense 5 18 (f ∘ put i):=plenty (V.inner i)

theorem ceiling729 (G:Layer 5 b D z f) (K:5<D) (V:Broad f)
    (M:16≤groupSize 3 4 ((f ∘ put i) ∘ put l) A)
    (P:Pressure 4 D 130 (child (child z i) l) ((f ∘ put i) ∘ put l) A):False:=by
  have W:=G.down (plenty_mixed (k:=17) V.outer) i
  have Q:=step_up W (by omega) P M (fun j=>V.inner i j A) (by decide) (by decide)
  have :=upper G K Q.2 (fun j=>V.outer j A)
  norm_num at this

end Torus.Pencil.Arbor.Depth.Spire
