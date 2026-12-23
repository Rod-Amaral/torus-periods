import TorusFiveArborShuttleDeny
namespace Torus.Pencil.Arbor.Depth.Shuttle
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
open Torus.Pencil.Arbor.Depth.Shoal
variable {b₁' b₂' t₁ t₂: F} {u₄:ℤ}

theorem full27 (G:Band 1 6 z f A B) (K:18≤groupSize 3 3 f A):
    PartialPrefix 3 3 6 z f A ∧ ∃x<3^3,f x=A ∧ 33≤need 3 1 6 z x:=by
  have E (i:F):groupSize 3 2 (f ∘ put i) A=6:=by
    rw [row_sum (i:=i) 2 f A zero_ne_one] at K
    have :=(G.down i).upper
    have :=(G.down (i+1)).upper
    have :=(G.down (i-1)).upper
    omega
  have Q (i:F):= (G.down i).toNode.nine (by rw [E];decide) (E i).le (fun K=>by rw [E] at K;contradiction)
  have D:=G.toNode.merge (by decide)
    (fun l=>by norm_num only [Nat.reduceAdd,Nat.reducePow];rw [E];decide) (fun l=>(Q l).1)
  obtain ⟨_,x,X,C,V⟩:=Q 0
  have J:=price_step G.good.lip D (i:=0) X C 1
  refine ⟨D,_,put_lt 0 X,C,?_⟩
  norm_num only [Nat.reduceAdd,E] at J V
  unfold Reserve.need at *
  omega

theorem full81 (G:Band 2 6 z f A B) (K:54≤groupSize 3 4 f A):
    PartialPrefix 3 4 6 z f A ∧ ∃x<3^4,f x=A ∧ 135≤need 4 1 6 z x:=by
  have E (i:F):groupSize 3 3 (f ∘ put i) A=18:=by
    have V (l:F):groupSize 3 3 (f ∘ put l) A≤18:=(G.down l).left.total
    rw [row_sum (i:=i) 3 f A zero_ne_one] at K
    have :=V i
    have :=V (i+1)
    have :=V (i-1)
    omega
  have Q (i:F):=full27 (G.down i) (E i).ge
  have D:=G.toNode.merge (by decide)
    (fun l=>by norm_num only [Nat.reduceAdd,Nat.reducePow];rw [E];decide) (fun l=>(Q l).1)
  obtain ⟨_,x,X,C,V⟩:=Q 0
  have J:=price_step G.good.lip D (i:=0) X C 1
  refine ⟨D,_,put_lt 0 X,C,?_⟩
  norm_num only [Nat.reduceAdd,E] at J
  omega

end Torus.Pencil.Arbor.Depth.Shuttle
