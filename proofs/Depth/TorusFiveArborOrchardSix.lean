import TorusFiveArborLevelSplit
import TorusFiveArborOrchardGather
namespace Torus.Pencil.Arbor.Depth.Orchard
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

theorem Seven.six (G:Seven z f A i l):
    PartialPrefix 3 3 6 z f A ∧ PartialPrefix 3 2 6 (child z i) (f ∘ put i) A:=by
  obtain ⟨P₁,V₁⟩:=G.advance (by decide:3≤3) (b:=3) rfl (agree_digit G.tree.tint A)
    G.ready (G.gain (by decide))
  obtain ⟨P₂,V₂⟩:=G.advance (by decide:3≤4) (b:=2) rfl P₁ V₁ (G.gain (by decide))
  exact G.advance (by decide:3≤5) (b:=1) rfl P₂ V₂ (G.gain (by decide))

def FullSigns (m d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∀r:F,r≠0 → ∃x<3^(m+1),f x=A ∧ 3^m≤load (m+1) d r z x

theorem FullSigns.raise (G:FullSigns m d (child z i) (f ∘ put i) A) (H:Lip 3 z):
    FullSigns (m+1) d z f A:=by
  intro r R
  obtain ⟨x,X,C,U⟩:=G r R
  refine ⟨_,put_lt i X,C,?_⟩
  rw [load_step H,pow_succ']
  exact le_trans (Nat.mul_le_mul_left 3 U) (Nat.le_add_left _ _)

theorem Seven.active (G:Seven z f A i l)
    (Q:¬Gain 1 7 (child (child z i) l) ((f ∘ put i) ∘ put l) A):
    FullSigns 0 6 (child (child z i) l) ((f ∘ put i) ∘ put l) A:=by
  intro r R
  by_contra! L
  let v:=child (child z i) l
  have H:=G.nine.good.restrict l
  have P:Prefix 3 1 6 v:=fun _ X _ Y=>(G.gain (le_refl 6)).share _ X (G.full _ X) _ Y (G.full _ Y)
  apply Q
  have Z:Silent 3 0 7 v:=by
    apply prefixSilent H P R
    intro x X
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (L _ X (G.full _ X)))
  refine ⟨?_,fun _=>trivial⟩
  intro x X _ y Y _
  exact Z.decide_more (by decide) H 0 x X y Y (by simp)

end Torus.Pencil.Arbor.Depth.Orchard
