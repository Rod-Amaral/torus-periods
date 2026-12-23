import TorusFiveArborPillarDepth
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

theorem low_peak (G:Band 3 6 z f A B) (U:Flow.Budget 3 4 2 5 5 z)
    (K:Short f A q) (L:Short f B q)
    (Q:14≤q) (E:matrix (f ∘ put i) 3 l A=q):matrix f 4 i A≤36:=by
  have P (h:F):matrix f 4 h A<3*q:=by
    by_contra! R
    have Z:=share_all G K Q R
    have V:matrix (f ∘ put h) 3 0 A=q:=by
      have :=K h 0
      have :=K h 1
      have :=K h 2
      change 3*q≤groupSize 3 4 (f ∘ put h) A at R
      rw [matrix_sum,sumcol] at R
      omega
    have :=upper81 G U K L Q V Z
    omega
  apply upper81 G U K L Q E
  exact (cap_local G P i).dominate (G.down i).good.lip (G.down i).tint
    (by decide) (price27 G K Q E).1 E.ge (by omega)

theorem drop (G:Band 3 6 z f A B) (W:Band 3 6 z f B A) (U:Flow.Budget 3 4 2 5 5 z)
    (K:Short f A (q+1)) (L:Short f B (q+1)) (Q:13≤q):Short f A q:=by
  intro i l
  have Y:=K i l
  by_contra! Z
  have E:matrix (f ∘ put i) 3 l A=q+1:=by omega
  have T:=low_peak G U K L (by omega) E
  have R:matrix f 4 i A+matrix f 4 i B=81:=(G.binary.down i).total G.ne
  have P (h:F):28≤matrix (f ∘ put i) 3 h A+(q+1):=by
    have N:matrix (f ∘ put i) 3 h A+matrix (f ∘ put i) 3 h B=27:=
      ((G.binary.down i).down h).total G.ne
    have :=L i h
    by_contra! J
    have V:matrix (f ∘ put i) 3 h B=q+1:=by omega
    have :=low_peak W U L K (by omega) V
    omega
  have C:matrix (f ∘ put i) 3 l A≤18:=((G.down i).down l).left.total
  have :=P (l+1)
  have :=P (l-1)
  unfold matrix at *
  rw [row_sum (i:=l) 3 _ _ zero_ne_one] at T
  omega

theorem reject_bands (G:Band 3 6 z f A B) (W:Band 3 6 z f B A) (U:Flow.Budget 3 4 2 5 5 z):
    False:=by
  suffices V:∀q:ℕ,13≤q → Short f A q → Short f B q → False from
    V 18 (by decide) (fun i l=>((G.down i).down l).left.total)
      (fun i l=>((W.down i).down l).left.total)
  intro q Q
  induction q,Q using Nat.le_induction with
  | base=>
    intro K L
    have :=K 0 0
    have :=L 0 0
    have N:matrix (f ∘ put 0) 3 0 A+matrix (f ∘ put 0) 3 0 B=27:=
      ((G.binary.down 0).down 0).total G.ne
    omega
  | succ q Q ih=>
    intro K L
    exact ih (drop G W U K L Q) (drop W G U L K Q)

end Torus.Pencil.Arbor.Depth.Pillar
