import TorusFiveArborSpireAdvance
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

theorem anchor (G:Layer 1 b D z f) (P:MarginAt 1 D z f A) (L:1<D)
    (Q:groupSize 3 2 f A=6) (S:Solid 3 1 (f ∘ put l) A):Pressure 2 D 12 z f A:=by
  have K:3≤groupSize 3 1 (f ∘ put l) A:=(full_size S).ge
  have X:=G.mono (by rw [Q];decide) K
  have T:Scaled.Tight 0 1 D 3 z f A:=P
  have J:=T.dominate G.good.lip G.tint L
    (fun _ U _ _ V _=>X _ U _ V) K (by decide)
  obtain ⟨x,Y,W⟩:=price_all (b:=0) G.good X S J (zero_add D)
  refine ⟨J,_,put_lt l Y,S _ Y,?_⟩
  rw [row_sum (i:=l) 1 _ _ zero_ne_one,full_size S] at Q
  unfold Jetty.fee tax at W
  norm_num only [Nat.reduceAdd,Nat.reducePow] at Q W
  omega

theorem first_lift (G:Layer 2 b D z f) (W:Orchard.Mixed 2 f)
    (P:MarginAt 2 D z f A) (Q:Peak.Both (matrix f 2) i A) (L:2<D)
    (E:matrix f 2 i A=6) (S:Solid 3 1 ((f ∘ put i) ∘ put l) A)
    (J:∀h:F,3≤matrix f 2 h A):
    12≤groupSize 3 3 f A ∧ Pressure 3 D 42 z f A:=by
  have H:=anchor (G.down W i) (step_margin G P Q) (by omega) E S
  have V:12≤groupSize 3 3 f A:=by
    rw [row_sum (i:=i) 2 f A zero_ne_one]
    have :=J (i+1)
    have :=J (i-1)
    unfold matrix at *
    omega
  exact ⟨V,climb G H E (by decide:3<6) J (by decide) (.inr P) L (by norm_num;omega)⟩

end Torus.Pencil.Arbor.Depth.Spire
