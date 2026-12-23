import TorusFiveArborBranchRayGateNumbers
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gate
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass

theorem Fork.swap (G:Fork z f i l h A r):Fork z f h l i A r:=
  ⟨G.grid,G.lh.symm,G.ih.symm,G.il.symm,G.right,G.left,G.low,G.sign,G.quiet⟩

theorem Fork.count (G:Fork z f i l h A r):63≤matrix f 4 i A:=by
  obtain ⟨_,S⟩:=G.left
  exact mass63 (G.grid.down i) S

theorem Fork.cap (G:Fork z f i l h A r) (Y:A≠B):matrix f 4 l B≤39:=by
  obtain ⟨_,S⟩:=G.left
  have E:=far_opp G.grid (by decide) S G.il Y
  have D:matrix f 4 l B=3*matrix f 3 l B:=
    Refract.scale (k:=1) (t:=2) (G.grid.good.restrict l).lip
      (G.grid.tint.down G.grid.good.lip l) B
  norm_num only [Nat.reducePow,Nat.reduceAdd] at E
  omega

theorem Fork.lowest (G:Fork z f i l h A r):3≤matrix f 4 l A:=by
  obtain ⟨B,C,U,V,K⟩:∃B C:F,A≠B ∧ A≠C ∧ B≠C:=
    ⟨A+1,A-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) A⟩
  have :=total f 4 l U V K
  have :=G.cap U
  have :=G.cap V
  omega

theorem Fork.thin (G:Fork z f i l h A r) (u:F):
    stripe 4 f (tint 3 4 z) A i u<matrix f 4 i A:=by
  obtain ⟨_,S⟩:=G.left
  by_contra! L
  have E:stripe 4 f (tint 3 4 z) A i u=matrix f 4 i A:=
    le_antisymm ((card_le_card (filter_subset _ _)).trans (pocket_size f A i).le) L
  exact internal (G.grid.down i) S G.sign
    (aligned G.grid.good.lip (agree_digit G.grid.tint A) E)
    (less G.grid.good.lip G.quiet (by decide) i)

def Tight (z:ℕ→ℤ) (f:ℕ→F) (i l A:F):Prop:=
  ∃u:F,Close (matrix f 4 i A) (matrix f 4 l A) (stripe 4 f (tint 3 4 z) A i u)

theorem Fork.tight (G:Fork z f i l h A r):Tight z f i l A ∨ Tight z f h l A:=by
  obtain ⟨_,S⟩:=G.left
  obtain ⟨_,T⟩:=G.right
  let g:=tint 3 4 z
  let v:=r*(h-i)
  have V:=split (agree_digit G.grid.tint A) G.il G.ih G.lh G.quiet
  have K:=select (V 0) (V 1) (V 2) (stripe_sum 4 f g A i)
    (shifted_sum f g A h 4 v) (shifted_sum f g A l 4 (r*(l-i)))
    (Nat.lt_of_lt_of_le (by decide) G.lowest) G.count G.swap.count
    (beside G.grid T G.lh.symm G.ih.symm G.il.symm) (beside G.grid S G.il G.ih G.lh)
    ⟨G.thin 0,G.thin 1,G.thin 2⟩ ⟨G.swap.thin _,G.swap.thin _,G.swap.thin _⟩
  rcases K with (K|K|K)|(K|K|K)
  · exact .inl ⟨_,K⟩
  · exact .inl ⟨_,K⟩
  · exact .inl ⟨_,K⟩
  · exact .inr ⟨_,K⟩
  · exact .inr ⟨_,K⟩
  exact .inr ⟨_,K⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Gate
