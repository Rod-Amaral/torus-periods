import TorusFiveArborShoalLift
namespace Torus.Pencil.Arbor.Depth.Shoal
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
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Pillar

def Capped (m d q:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∀r:F,r≠0 → ∀x<3^m,f x=A → load m d r z x≤q

theorem locked (G:Layer 2 4 6 z f) (W:Orchard.Mixed 2 f)
    (P:Capped 3 3 6 z f A) (E:busy (matrix f 2) i A)
    (Q:5≤matrix f 2 i A) (S:Solid 3 1 ((f ∘ put i) ∘ put o) A):
    PartialPrefix 3 2 4 (child z i) (f ∘ put i) A ∧
    ∃x<3^2,f (put i x)=A ∧ 12≤need 2 3 4 (child z i) x:=by
  have K:3≤groupSize 3 1 ((f ∘ put i) ∘ put o) A:=(full_size S).ge
  have X:=(G.join_three W S E).2
  have V:=G.down W i
  have M:Scaled.Tight 0 1 4 3 (child z i) (f ∘ put i) A:=by
    intro d L D r R x Y C
    rcases (show d=2 ∨ d=3 by omega) with rfl|rfl
    · have J:=Peak.limit G.good G.tint R (i:=i) (A:=A) Y C
      have U:=Peak.positive (M:=matrix f 2) (i:=i) (A:=A) E R
      norm_num only [Nat.reducePow,Nat.reduceAdd] at J ⊢
      omega
    have H:=P _ R _ (put_lt i Y) C
    rw [load_step G.good.lip] at H
    norm_num only [Nat.reduceAdd] at H ⊢
    omega
  have J:=M.dominate V.good.lip V.tint (by decide)
    (fun _ U _ _ Y _=>(pow_dvd_pow _ (by decide:4≤6)).trans (X _ U _ Y)) K (by decide)
  obtain ⟨x,Y,H⟩:=price_all (b:=2) V.good X S J rfl
  refine ⟨J,_,put_lt o Y,S _ Y,?_⟩
  unfold matrix at Q
  rw [row_sum (i:=o) 1 _ _ zero_ne_one,full_size S] at Q
  unfold Jetty.fee Jetty.tax at H
  norm_num only [Nat.reducePow,Nat.reduceAdd] at Q H
  omega

end Torus.Pencil.Arbor.Depth.Shoal
