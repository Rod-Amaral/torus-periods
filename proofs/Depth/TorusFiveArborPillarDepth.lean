import TorusFiveArborPillarTop
namespace Torus.Pencil.Arbor.Depth.Pillar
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

theorem price27 (G:Band 3 6 z f A B) (K:Short f A q)
    (Q:14≤q) (E:matrix (f ∘ put i) 3 l A=q):
    PartialPrefix 3 3 5 (child (child z i) l) ((f ∘ put i) ∘ put l) A ∧
    ∃x<3^3,((f ∘ put i) ∘ put l) x=A ∧ q+15≤need 3 2 5 (child (child z i) l) x:=by
  have H:=(G.down i).down l
  unfold matrix at E
  obtain ⟨e,_,_,P,x,X,C,D₁⟩:=top H (Q.trans_eq E.symm)
    (fun R L=>lift_local G K (E.symm.trans_lt L) i l)
  have D₂:=price_step H.good.lip P (i:=e) X C 2
  have Y:groupSize 3 2 (((f ∘ put i) ∘ put l) ∘ put e) A≤6:=(H.down e).upper
  refine ⟨P,put e x,put_lt _ X,C,?_⟩
  norm_num only [Nat.reduceAdd] at D₂
  omega

theorem share_all (G:Band 3 6 z f A B) (K:Short f A q)
    (Q:14≤q) (E:3*q≤matrix f 4 i A):
    PartialPrefix 3 4 5 (child z i) (f ∘ put i) A:=by
  have V (h:F):matrix (f ∘ put i) 3 h A=q:=by
    have :=K i h
    have :=K i (h+1)
    have :=K i (h-1)
    change 3*q≤groupSize 3 4 (f ∘ put i) A at E
    rw [row_sum (i:=h) 3 _ _ zero_ne_one] at E
    unfold matrix at *
    omega
  apply join_five (G.down i).toNode (by decide)
  · intro l
    have P:=V l
    unfold matrix at P
    norm_num only [Nat.reduceAdd,Nat.reducePow]
    omega
  exact fun l=>(price27 G K Q (V l)).1

theorem upper81 (G:Band 3 6 z f A B) (U:Flow.Budget 3 4 2 5 5 z)
    (K:Short f A q) (L:Short f B q)
    (Q:14≤q) (E:matrix (f ∘ put i) 3 l A=q)
    (P:PartialPrefix 3 4 5 (child z i) (f ∘ put i) A):matrix f 4 i A≤36:=by
  obtain ⟨_,x,X,C,D₁⟩:=price27 G K Q E
  have D₂:=price_step (G.down i).good.lip P (i:=l) X C 2
  have D₃:=price_step G.good.lip (agree_digit G.tint A) (i:=i) (put_lt l X) C 2
  rw [row_sum (i:=i) 4 _ _ zero_ne_one] at D₃
  have H:=U.three (put_lt i (put_lt l X))
  have :=L.low G (i+1)
  have :=L.low G (i-1)
  unfold matrix at *
  norm_num only [Nat.reduceAdd,Nat.reducePow] at H D₂ D₃
  omega

end Torus.Pencil.Arbor.Depth.Pillar
