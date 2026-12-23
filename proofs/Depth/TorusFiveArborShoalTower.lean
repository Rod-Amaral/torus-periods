import TorusFiveArborShoalCost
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

theorem gather27 (G:Layer 2 4 6 z f) (W:Orchard.Mixed 2 f)
    (P:Capped 3 3 6 z f A) (E:busy (matrix f 2) i A)
    (Q:5≤matrix f 2 i A) (S:Solid 3 1 ((f ∘ put i) ∘ put o) A)
    (L:∀h:F,3≤matrix f 2 h A):
    ∃x<3^3,f x=A ∧ 42≤need 3 3 4 z x:=by
  obtain ⟨U,x,X,C,K⟩:=locked G W P E Q S
  have B:=G.budget.three (put_lt i X)
  have T:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A:=
    fun _ X C _ Y F₁=>(pow_dvd_pow _ (by decide:3≤4)).trans (U _ X C _ Y F₁)
  unfold matrix at Q
  have D:=gather_limited G.good.lip (agree_digit G.tint A) T X C
    (rfl:groupSize 3 2 (f ∘ put i) A=matrix f 2 i A) L P K
    (show need 3 (3+1) 3 z (put i x)≤3*12+9 from B) (by omega) (by omega)
  have J:=price_step G.good.lip D (i:=i) X C 3
  rw [row_sum (i:=i) 2 f A zero_ne_one] at J
  have :=L (i+1)
  have :=L (i-1)
  unfold matrix at *
  norm_num only [Nat.reduceAdd] at J
  exact ⟨_,put_lt i X,C,by omega⟩

theorem gather81 (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f)
    (M:Orchard.Mixed 2 (f ∘ put l))
    (P:Capped 3 3 6 (child z l) (f ∘ put l) A) (E:busy (matrix (f ∘ put l) 2) i A)
    (Q:5≤matrix (f ∘ put l) 2 i A)
    (S:Solid 3 1 (((f ∘ put l) ∘ put i) ∘ put o) A)
    (L:∀h:F,3≤matrix (f ∘ put l) 2 h A):
    matrix f 3 (l+1) A+matrix f 3 (l-1) A≤9:=by
  obtain ⟨x,X,C,K⟩:=gather27 (G.down W l) M P E Q S L
  have B:=G.budget.three (put_lt l X)
  have J:=price_step G.good.lip (agree_digit G.tint A) (i:=l) X C 3
  rw [row_sum (i:=l) 3 f A zero_ne_one] at J
  unfold matrix
  norm_num only [Nat.reduceAdd,Nat.reducePow] at J B
  omega

end Torus.Pencil.Arbor.Depth.Shoal
