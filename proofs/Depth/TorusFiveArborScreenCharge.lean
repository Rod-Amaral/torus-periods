import TorusFiveArborScreenBlock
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

theorem Panel.both (G:Panel z g) (D:9≤matrix g 3 i A)
    (Q:16≤Matrix.rays (matrix g 3) i A 1) (L:16≤Matrix.rays (matrix g 3) i A 2):
    3*matrix g 3 i A≤sumcol (matrix g 3) A:=by
  have B:=G.basin i
  have E:=(Zebra.minimum B).2
  obtain ⟨j,J,_,_,V⟩:=B.pick (Summit.mixed B) (by omega) (A:=A) D
  apply G.sum
  unfold matrix at J
  apply Peak.gather B.good.lip (agree_digit B.color A) V (by omega)
  intro r R x X C
  have K:=Peak.limit G.good G.color R X (i:=i) (A:=A) C
  norm_num only [Nat.reducePow] at K
  norm_num only [Nat.reduceAdd]
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;>omega

theorem Panel.cell (G:Panel z g) (R:r≠0)
    (D:12≤matrix g 3 i A) (Q:13≤Matrix.rays (matrix g 3) i A r)
    (L:13≤Matrix.rays (matrix g 3) i A (-r))
    (W:13≤matrix g 3 i A ∨ 16≤Matrix.rays (matrix g 3) i A r):
    Zebra.Cell (child z i) (g ∘ put i) A r:=by
  refine ⟨G.basin i,D,R,?_,?_⟩
  · intro x X C
    have K:=Peak.limit G.good G.color R X (i:=i) (A:=A) C
    norm_num only [Nat.reducePow] at K
    change 3*load 3 4 r (child z i) x<matrix g 3 i A
    omega
  intro x X C
  have K:=Peak.limit G.good G.color (neg_ne_zero.mpr R) X (i:=i) (A:=A) C
  norm_num only [Nat.reducePow] at K
  omega

theorem Panel.high (G:Panel z g) (D:13≤matrix g 3 i A)
    (Q:13≤Matrix.rays (matrix g 3) i A 1) (L:13≤Matrix.rays (matrix g 3) i A 2):
    let M:=matrix g 3
    3*M i A≤sumcol M A ∧ Zebra.peak M i 1+Zebra.peak M i 2+5*M i A≤96:=by
  have K:=G.cell one_ne_zero (show 12≤matrix g 3 i A by omega) Q
    (by rw [show -(1:F)=2 by decide];exact L) (.inl D)
  have Z:=G.sum K.aligned
  obtain ⟨x,X,C,V⟩:=K.bill
  have I:groupSize 3 3 (g ∘ put i) A≠12:=by change matrix g 3 i A≠12;omega
  rw [ite_eq_right I] at V
  change matrix g 3 i A+13≤_ at V
  have U:=G.spent X (i:=i) (A:=A) C
  intro M
  unfold M
  omega

theorem Panel.middle (G:Panel z g) (D:12≤matrix g 3 i A)
    (Q:13≤Matrix.rays (matrix g 3) i A 1) (L:13≤Matrix.rays (matrix g 3) i A 2)
    (W:16≤Matrix.rays (matrix g 3) i A 1 ∨ 16≤Matrix.rays (matrix g 3) i A 2):
    3*matrix g 3 i A≤sumcol (matrix g 3) A:=by
  rcases W with W|W
  · exact G.sum (G.cell one_ne_zero D Q (by rw [show -(1:F)=2 by decide];exact L) (.inr W)).aligned
  exact G.sum (G.cell (by decide:(2:F)≠0) D L (by rw [show -(2:F)=1 by decide];exact Q)
    (.inr W)).aligned

end Torus.Pencil.Arbor.Depth.Screen
