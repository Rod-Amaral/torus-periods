import TorusFiveArborCaravanHigh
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

theorem shifted (f:ℕ→F) (m:ℕ) (A:F):
    groupSize 3 m f A+groupSize 3 m f (A+1)+groupSize 3 m f (A-1)=3^m:=by
  have P:=col_sum f m
  rcases Torus.Pencil.Trio.cases3 A with rfl|rfl|rfl
  · rw [zero_add,show (0:F)-1=2 by decide]
    exact P
  · rw [show (1:F)+1=2 by decide,sub_self];omega
  rw [show (2:F)+1=0 by decide,show (2:F)-1=1 by decide];omega

theorem crossing (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (S:Solid 3 m (f ∘ put i) A) {v₁:F} (V:v₁≠0):
    matrix f m (i+1) (A+v₁)=0 ∨ matrix f m (i-1) (A-v₁)=0:=by
  by_cases L:matrix f m (i+1) (A+v₁)=0
  · exact Or.inl L
  obtain ⟨I,J,K,r,R,U,Q⟩:=route i A (by decide:(1:F)≠0) V
  have B:=Matrix.rays_bound H T (Nat.pos_of_ne_zero L) R
  rw [line_sum I J K U Q,show matrix f m i A=3^m from full_size S] at B
  exact Or.inr (by omega)

theorem dilemma (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (S:Solid 3 m (f ∘ put i) A):
    2*3^m≤groupSize 3 (m+1) f A ∨
    groupSize 3 (m+1) f (A+1)=0 ∨ groupSize 3 (m+1) f (A-1)=0:=by
  have U:=crossing H T S (by decide:(1:F)≠0)
  have V:=crossing H T S (by decide:(-(1:F))≠0)
  rw [←sub_eq_add_neg,sub_neg_eq_add] at V
  rw [row_sum (i:=i) m f A zero_ne_one,row_sum (i:=i) m f (A+1) zero_ne_one,
    row_sum (i:=i) m f (A-1) zero_ne_one]
  have L:=shifted (f ∘ put i) m A
  have B:=shifted (f ∘ put (i+1)) m A
  have C:=shifted (f ∘ put (i-1)) m A
  have Z:=full_size S
  unfold matrix at U V
  omega

theorem majority (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (S:Solid 3 m (f ∘ put i) A):
    ∃B:F,3^(m+1)≤2*groupSize 3 (m+1) f B:=by
  by_contra! R
  have U:=dilemma H T S
  have :=shifted f (m+1) A
  have :=R A
  have :=R (A+1)
  have :=R (A-1)
  simp only [pow_succ'] at *
  omega

end Torus.Pencil.Arbor.Depth.Caravan
