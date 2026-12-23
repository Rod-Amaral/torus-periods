import TorusFiveArborBranchRayValeRaise
namespace Torus.Pencil.Arbor.Depth.BranchRay.Vale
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
open Torus.Pencil.Arbor.Depth.BranchRay.Route
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {C:F}
variable {α₀ β₀ χ₀ : ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Prism


theorem Island.le (G:Island 5 f A l) (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (I:i≠l) (N:B≠A) (h u:F):
    groupSize 3 5 (f ∘ put l) B≤3*matrix (above 5 z i) 4 h u:=by
  obtain ⟨x,X,U⟩:=(G.ridge H T I).bank h |>.many u
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr N) (sub_ne_zero.mpr I.symm)
  have E:A+r*(l-i)=B:=by
    rw [show r*(l-i)=B-A from div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)]
    abel
  have K:=G.trade H T I R X h
  change above 5 z i (put h x)=u at U
  rw [U,E] at K
  norm_num only [Nat.reduceAdd] at K
  omega

theorem Island.eightyone (G:Island 5 f A l) (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (N:B≠A):groupSize 3 5 (f ∘ put l) B≤81:=by
  have I:l+1≠l:=by simp
  have :=G.le H T I N 0 0
  have :=G.le H T I N 0 1
  have :=G.le H T I N 0 2
  have K:=col_sum (above 5 z (l+1) ∘ put (0:F)) 4
  unfold matrix at *
  norm_num only [Nat.reducePow] at K
  omega

theorem Island.lower (G:Island 5 f A l) (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f):
    567≤groupSize 3 6 f A:=by
  have X:groupSize 3 5 (f ∘ put (l+1)) A=243:=full_size (G.outer _ (by simp))
  have Y:groupSize 3 5 (f ∘ put (l-1)) A=243:=full_size (G.outer _ (by simp))
  rw [row_sum (i:=l) 5 f A zero_ne_one,X,Y]
  have K:=three_labels (f ∘ put l) 5 A one_ne_zero
  have :=G.eightyone H T (by simp:A+1≠A)
  have :=G.eightyone H T (by simp:A-1≠A)
  norm_num only [Nat.reducePow] at K
  omega

theorem islands729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 4 ((f ∘ put i) ∘ put h) A) (V:Many 6 f):
    ∃l:F,i≠l ∧ Island 5 f A l ∧ 567≤groupSize 3 6 f A ∧
      ∀j:F,j≠l → Ridge (child z j) (above 5 z j):=by
  obtain ⟨l,L,G⟩:=cluster H T (Prism.solid729 H T S) V
  exact ⟨l,L,G,G.lower H T,fun _ J=>G.ridge H T J⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Vale
