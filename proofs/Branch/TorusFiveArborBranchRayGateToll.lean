import TorusFiveArborBranchRayGatePrice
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
open Torus.Pencil.Arbor.Depth.Confluence

theorem Bright.toll (G:Bright z f i A B r) (I:i≠l) (Z:y<3^4) (T:f y=A):
    18≤Flow.toll 3 4 z y 3 1+Flow.toll 3 4 z y 3 2:=by
  have X:=G.center
  have Y:∃x<3^3,f (put i x)=A ∧ tint 3 3 z (put i x)≠B:=by
    by_contra! L
    rw [part_count,fullstripe] at X
    · exact lt_irrefl _ X
    intro w W
    obtain ⟨y,Y,rfl⟩:=mem_image.mp W
    exact L _ (mem_range.mp (mem_filter.mp Y).1) (mem_filter.mp Y).2
  obtain ⟨x,X₀,D,E⟩:=Y
  let C:=tint 3 3 z (put i x)
  let q:=(B-C)/(l-i)
  have Q:q≠0:=div_ne_zero (sub_ne_zero.mpr E.symm) (sub_ne_zero.mpr I.symm)
  obtain ⟨w,W,L⟩:=Torus.Pencil.Trio.other I
  have K:=stripe_cost (agree_digit G.grid.tint A) (i:=i) X₀ D (rfl:C=C) q
  rw [rays_ext _ I L.symm W.symm,show C+q*(l-i)=B by
    rw [show q*(l-i)=B-C from div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)]
    ring] at K
  have F₁:=(G.equal I).trans (G.off I)
  rw [part_count] at F₁
  have F₂:=toll_ge (put_lt i X₀) ((agree_digit G.grid.tint A) _ Z T _ (put_lt i X₀) D) q
  norm_num only [Nat.reduceAdd] at K F₂
  rcases (show ∀q:F,q≠0→q=1 ∨ q=2 by decide) q Q with U|U <;> rw [U] at F₂ K <;> omega

theorem Bright.impossible (G:Bright z f i A B r):False:=by
  have I:i≠i+1:=by simp
  let l:=i+1
  obtain ⟨x,X,C,D⟩:=G.price I
  have Z:=put_lt l X
  have W:=G.toll I Z C
  have M:=G.grid.budget.three Z
  have P:PartialPrefix 3 4 4 z (mark 3 z f A B) 0:=nested (agree_digit G.grid.tint A) B
  have Y:=G.equal I
  rw [part_count] at Y
  have E:mark 3 z f A B (put l x)=0:=(Confluence.marked _ _ _ _ _ _).mpr ⟨C,stripe_eq Y X C⟩
  have V:=Groups.price_step G.grid.good.lip P (i:=l) X E 3
  have F₁:groupSize 3 3 (mark 3 z f A B ∘ put l) 0=18:=(G.equal I).trans (G.off I)
  have :=G.high
  have :=G.count
  rw [flow_parts] at M
  unfold l at *
  norm_num only [Nat.reduceAdd,Nat.reducePow] at M V
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gate
