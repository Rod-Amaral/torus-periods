import TorusFiveArborScreenFour
namespace Torus.Pencil.Arbor.Depth.Screen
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

theorem warm4 (G:Basin z g) (P:Peak.Both (matrix g 2) i A)
    (Q:∀j:F,matrix g 2 j A=4):PartialPrefix 3 2 4 (child z i) (g ∘ put i) A:=by
  let M:=matrix g 2
  have K (j:F):M j A+M j (A+1)+M j (A-1)=9:=
    three_labels (g ∘ put j) 2 A one_ne_zero
  have S:Matrix.rays M i A 1+Matrix.rays M i A 2=10:=by
    unfold Matrix.rays
    rw [show A+2=A-1 from (show ∀A:F,A+2=A-1 by decide) A,
      show A-2=A+1 from (show ∀A:F,A-2=A+1 by decide) A]
    have V:=K (i+1)
    have D:=K (i-1)
    change ∀j:F,M j A=4 at Q
    rw [Q] at V D;omega
  by_cases W:7≤Matrix.rays M i A 1
  · exact gate4 G (Q i) P one_ne_zero W
  by_cases L:7≤Matrix.rays M i A 2
  · exact gate4 G (Q i) P (by decide:(2:F)≠0) L
  apply G.tone (Summit.mixed G) (Q i).ge one_ne_zero
  rw [Strong,show -(1:F)=2 by decide]
  unfold M at S W L
  exact ⟨by omega,.inl (by omega)⟩

theorem gain4 (G:Basin z g) (Q:Zebra.Ordinary (matrix g 2))
    (W:Zebra.Level (matrix g 2)) (A:F):Gain 3 4 z g A:=by
  refine ⟨agree_digit G.color A,fun i=>?_⟩
  have K:PartialPrefix 3 2 4 (child z i) (g ∘ put i) A:=by
    by_cases D:matrix g 2 i A≤1
    · exact Route.unique D _ _
    obtain ⟨V,L,J,U|U⟩:=Q i A (by omega)
    · exact Zebra.warm G V U
    exact warm4 G ⟨L,J⟩ (W _ U).1
  refine ⟨K,fun j=>⟨?_,fun _=>trivial⟩⟩
  by_cases L:matrix g 2 i A≤1
  · have V:groupSize 3 2 (g ∘ put i) A≤1:=L
    rw [row_sum (i:=j) 1 _ _ zero_ne_one] at V
    apply Route.unique
    norm_num only [Nat.reduceAdd]
    omega
  have P:Peak.Both (matrix g 2) i A:=⟨(Q i A (by omega)).2.1,(Q i A (by omega)).2.2.1⟩
  apply trio_push (G.good.restrict i).lip K _ j
  intro r R x X C
  have Z:=Peak.blocked G.good G.color P R X C
  norm_num at Z;omega


theorem small (G:Basin z g) (L:High (matrix g 2)≤12):Low (matrix g 2)<4:=by
  by_contra! D
  obtain ⟨Q,W⟩:=(Zebra.selection G).2 D L
  exact Zebra.rejects G D L (gain4 G Q W)

end Torus.Pencil.Arbor.Depth.Screen
