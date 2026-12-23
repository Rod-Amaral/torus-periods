import TorusFiveArborConfluenceRows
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

theorem price13 (G:Basin z g) (H:13≤groupSize 3 3 g A)
    (Q:∀r:F,r≠0 → ∀x<3^3,g x=A → load 3 4 r z x<9):
    PartialPrefix 3 3 5 z g A ∧ ∃x<3^3,g x=A ∧ groupSize 3 3 g A+13≤need 3 2 5 z x:=by
  obtain ⟨i,D,K,P,V⟩:=G.pick (Summit.mixed G) (by have :=Zebra.minimum G;omega) (A:=A) (by omega)
  have J:∀j:F,4≤matrix g 2 j A ∧ matrix g 2 j A≤5:=
    (rows G).1 A (by rw [←matrix_sum];exact H)
  have E:matrix g 2 i A=5:=by have:=J i;omega
  have U (r:F) (R:r≠0) (x:ℕ) (X:x<3^2) (C:g (put i x)=A):load 2 4 r (child z i) x<3:=by
    have :=Q r R _ (put_lt i X) C
    rw [load_step G.good.lip] at this
    omega
  obtain ⟨_,x,X,C,W⟩:=five G P V E H U
  have B:PartialPrefix 3 3 5 z g A:=
    gather G.good.lip (agree_digit G.color A) (i:=i) V X C E (by decide:4<5)
      (fun j=>(J j).1) Q W (G.low _ (put_lt i X))
  have L:=price_step G.good.lip B (i:=i) X C 2
  unfold matrix at E
  norm_num only [Nat.reduceAdd] at L
  exact ⟨B,_,put_lt i X,C,by omega⟩

theorem upper13 (G:Bank z g) (D:13≤matrix g 3 i A)
    (E:Peak.Both (matrix g 3) i A):
    ∃x<3^4,Flow.toll 3 4 z x 4 1+Flow.toll 3 4 z x 4 2+
      sumcol (matrix g 3) A+2*matrix g 3 i A≤96:=by
  obtain ⟨_,x,X,C,V⟩:=price13 (G.basin i) (A:=A) D (fun r R y Y W=>by
    have K:=Peak.limit G.good G.color R (i:=i) (A:=A) Y W
    have :=Peak.positive E R
    norm_num only [Nat.reducePow] at K
    omega)
  have W:=G.spent X (i:=i) (A:=A) C
  rw [matrix_sum g 3] at W
  refine ⟨_,put_lt i X,?_⟩
  change matrix g 3 i A+13≤_ at V
  omega

end Torus.Pencil.Arbor.Depth.Confluence
