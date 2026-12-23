import TorusFiveArborJettyLayer
namespace Torus.Pencil.Arbor.Depth.Jetty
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

theorem Layer.join_three (G:Layer 2 (b+1) D z f) (W:Orchard.Mixed 2 f)
    (S:Solid 3 1 ((f ∘ put i) ∘ put l) A) (E:Peak.Both (matrix f 2) i A):
    PartialPrefix 3 2 3 (child z i) (f ∘ put i) A ∧
    Prefix 3 1 D (child (child z i) l):=by
  have B:=G.down W i
  have U:groupSize 3 2 (f ∘ put i) A<9:=W.upper i A
  have M:Scaled.Tight 0 1 3 3 (child z i) (f ∘ put i) A:=by
    intro d D J r R x X C
    have V:=Peak.limit G.good G.tint R (i:=i) (A:=A) X C
    have :=Peak.positive E R
    rw [show d=2 by omega]
    norm_num only [Nat.reduceAdd]
    omega
  have K:3≤groupSize 3 1 ((f ∘ put i) ∘ put l) A:=(full_size S).ge
  have Q:=B.mono U K
  have L:=G.join
  refine ⟨M.dominate B.good.lip B.tint (by decide) ?_ K (by decide),Q⟩
  exact fun _ X _ _ Y _=>(pow_dvd_pow _ (by omega:3≤D)).trans (Q _ X _ Y)

theorem Layer.charge (G:Layer 2 (b+1) D z f) (W:Orchard.Mixed 2 f)
    (S:Solid 3 1 ((f ∘ put i) ∘ put l) A) (E:Peak.Both (matrix f 2) i A):
    3*fee (f ∘ put i) A l + sumcol (matrix f 2) A≤18+matrix f 2 i A:=by
  obtain ⟨P,Q⟩:=G.join_three W S E
  have L:=G.join
  obtain ⟨x,X,V⟩:=price_all (b:=b) (G.down W i).good Q S P (by omega)
  have Z:=price_step G.good.lip (agree_digit G.tint A) (i:=i) (put_lt l X) (S _ X) (b+1)
  have J:=G.budget.three (put_lt i (put_lt l X))
  rw [matrix_sum f 2] at Z
  change _ ≤matrix f 2 i A+_ at Z
  norm_num only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at Z J
  omega

theorem Layer.over (G:Layer 2 (b+1) D z f) (W:Orchard.Mixed 2 f)
    (K:7≤matrix f 2 i A) (E:Peak.Both (matrix f 2) i A):
    sumcol (matrix f 2) A≤matrix f 2 i A+3:=by
  obtain ⟨l,V,_⟩:=Canopy.fullest 1 (f ∘ put i) A
  have N:7≤groupSize 3 2 (f ∘ put i) A:=K
  norm_num only [Nat.reduceAdd] at V
  have S:Solid 3 1 ((f ∘ put i) ∘ put l) A:=Groups.enough (by norm_num;omega)
  have C:=G.charge W S E
  have :=away_sum 3 1 ((f ∘ put i) ∘ put (l+1)) A
  have :=away_sum 3 1 ((f ∘ put i) ∘ put (l-1)) A
  rw [row_sum (i:=l) 1 _ _ zero_ne_one,full_size S] at N
  unfold fee tax at C
  omega

end Torus.Pencil.Arbor.Depth.Jetty
