import TorusFiveArborBranchRayPeakGate
namespace Torus.Pencil.Arbor.Depth.BranchRay.Peak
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


theorem Basin.triple_small (G:Basin z g) (M:Mixed g) (i h A:F)
    (Q:3≤matrix (g ∘ put i) 1 h A):groupSize 3 2 (g ∘ put i) A≤3:=by
  have H:=G.good.restrict i
  have S:Solid 3 1 ((g ∘ put i) ∘ put h) A:=Groups.enough Q
  have K:Gain 1 4 (child (child z i) h) ((g ∘ put i) ∘ put h) A:=
    ⟨fun _ X _ _ Y _=>G.solid M S _ X _ Y,fun _=>trivial⟩
  obtain ⟨y,Y,_,L⟩:=Reserve.start (k:=0) (b:=3) (H.restrict h) K S
  norm_num [penalty] at L
  have D:=deposit H.lip Y h 4 3
  have V:=price_step G.good.lip (agree_digit G.color A) (i:=i) (put_lt h Y) (S _ Y) 3
  have T:=G.low _ (put_lt i (put_lt h Y))
  norm_num only [Nat.reduceAdd] at D V
  have E:groupSize 3 3 g A ≤ groupSize 3 2 (g ∘ put i) A:=by omega
  have W:=price_step H.lip (G.pass E S M) (i:=h) Y (S _ Y) 3
  rw [full_size S] at W
  rw [row_sum (i:=i) 2 g A zero_ne_one] at V
  norm_num only [Nat.reduceAdd,Nat.reducePow] at W
  omega

theorem Basin.table (G:Basin z g) (M:Mixed g) (i:F):
    Matrix.label (matrix g 2 i)∈Matrix.labels ∧
    (∀j u:F,matrix (g ∘ put i) 1 j u≤2) ∧
    (∀u:F,4≤matrix g 2 i u → ∃j:F,matrix (g ∘ put i) 1 j u=2 ∧ Both (matrix (g ∘ put i) 1) j u):=
  Peak.table (G.good.restrict i) (G.color.down G.good.lip i) (G.triple_small M i)

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
