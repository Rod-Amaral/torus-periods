import TorusFiveArborConfluenceTest
namespace Torus.Pencil.Arbor.Depth.Confluence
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

theorem price_bound (G:Bank z g) (X:x<3^4) (r:F):
    peak (matrix g 3) r≤Flow.toll 3 4 z x 4 r:=by
  have K (i:F) (u:F):Zebra.hit (matrix g 3) i u r≤Flow.toll 3 4 z x 4 r:=by
    unfold Zebra.hit
    split
    · omega
    exact G.toll X (by omega:0<matrix g 3 i u) _
  have E (i:F):Zebra.peak (matrix g 3) i r≤Flow.toll 3 4 z x 4 r:=
    max_le (K _ 0) (max_le (K _ 1) (K _ 2))
  exact max_le (E 0) (max_le (E 1) (E 2))

theorem dominant (G:Bank z g) (i A:F):Dominant (matrix g 3) i A:=by
  intro D E V
  obtain ⟨x,X,W⟩:=upper13 G D ⟨E,V⟩
  have :=price_bound G X 1
  have :=price_bound G X 2
  omega

theorem twin_four (G:Bank z g) (T:Twin (matrix g 3) i A B):
    ∀j:F,matrix (g ∘ put i) 2 j A=4:=by
  obtain ⟨D,_,_,_,_,L,Q,W⟩:=T
  apply four (G.basin i) D
  · intro r R x X C
    have V:=Peak.limit G.good G.color R (i:=i) (A:=A) X C
    norm_num only [Nat.reducePow] at V
    rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;>omega
  intro x X C
  have V:=G.spent X (i:=i) (A:=A) C
  rw [matrix_sum g 3] at V
  have :=price_bound G (put_lt i X) 1
  have :=price_bound G (put_lt i X) 2
  omega

theorem no_twins (G:Bank z g) (i A B:F):¬Twin (matrix g 3) i A B:=by
  intro T
  have K:=G.basin i
  have U:=twin_four G T
  obtain ⟨D,E,N,W,V,_⟩:=T
  have L:sumcol (matrix (g ∘ put i) 2) A=12:=(Zebra.col g i A).trans D
  have J:sumcol (matrix (g ∘ put i) 2) B=12:=(Zebra.col g i B).trans E
  have Y:=(rows K).2 A B L J U
  obtain ⟨C,M,O⟩:=Torus.Pencil.Trio.other N
  apply Prism.fail (A:=A) (B:=B) (C:=C) (g:=g ∘ put i) (z:=child z i)
  refine ⟨K,N,O.symm,M.symm,uniform12 G D U ⟨W.1,W.2.1⟩ W.2.2,
    uniform12 G E Y ⟨V.1,V.2.1⟩ V.2.2,?_⟩
  intro j
  refine ⟨U j,Y j,?_⟩
  let v:=g ∘ put i ∘ put j
  have P₂:groupSize 3 2 v A+groupSize 3 2 v B+groupSize 3 2 v C=9:=by
    have P₃:=Braid.row (groupSize 3 2 v) N O.symm M.symm
    rw [←P₃]
    rw [sum3];exact col_sum v 2
  have V₁:groupSize 3 2 v A=4:=U j
  have V₂:groupSize 3 2 v B=4:=Y j
  change groupSize 3 2 v C=1
  omega

end Torus.Pencil.Arbor.Depth.Confluence
