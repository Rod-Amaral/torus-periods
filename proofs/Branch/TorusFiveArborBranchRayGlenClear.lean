import TorusFiveArborBranchRayGlenSix
namespace Torus.Pencil.Arbor.Depth.BranchRay.Glen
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

theorem left_count (P:Pair81 z f i l h A B C) (o:F):
    18≤matrix f 3 l A ∧ (matrix f 3 l A=18 → matrix (f ∘ put l) 2 o A=6 ∧
      matrix (f ∘ put l) 2 o B=3):=by
  obtain ⟨u,v,I,J,K⟩:∃u v:F,o≠u ∧ o≠v ∧ u≠v:=
    ⟨o+1,o-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) o⟩
  have E:matrix f 3 l A=matrix (f ∘ put l) 2 o A+
      (matrix (f ∘ put l) 2 u A+matrix (f ∘ put l) 2 v A):=sum_total _ _ _ I J K
  have :=P.six o
  have :=P.six u
  have :=P.six v
  have :=P.row o
  omega

theorem clear (P:Pair81 z f i l h A B C) (W:matrix f 3 l A=18):
    PartialPrefix 3 3 3 (child z l) (f ∘ put l) A:=by
  obtain ⟨x,X,D⟩:=Wave.present_iff.mpr P.right
  let r:=(A-B)/(l-h)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr P.ab) (sub_ne_zero.mpr P.lh)
  have Y:Ray 3 2 (child z l) (f ∘ put l) A r:=projected P.grid.good P.grid.tint
    P.lh.symm X R (by change f (put h x)=B at D;rw [D];exact (div_mul_cancel₀ _ (sub_ne_zero.mpr P.lh)).symm)
  apply row (P.grid.good.restrict l) (P.grid.tint.down P.grid.good.lip l)
    (fun o=>((left_count P o).2 W).1) _ R Y
  intro o
  apply common_busy _ P.ab.symm P.bc P.ac
  intro u _
  rw [((left_count P u).2 W).2]
  decide

theorem all_lit (P:Pair81 z f i l h A B C) (W:matrix f 3 l A=18):
    ∀o:F,0<matrix (f ∘ put l) 2 o B:=fun o=>by rw [((left_count P o).2 W).2];decide

theorem disperse (P:Pair81 z f i l h A B C) (W:matrix f 3 l A=18):
    ¬Prefix 3 3 3 (child z i):=by
  intro Z
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr P.ab.symm) (sub_ne_zero.mpr P.il.symm)
  have K:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr P.il.symm)).symm
  have H:=P.grid.good.restrict i
  have V (o:F):Silent 3 1 3 (localz z i o):=by
    apply prefixSilent (H.restrict o) (Z.down H.lip o) R
    intro x X
    have B₁:Reciprocal.Block 3 2 2 (put i ∘ put o) z (localz z i o):=
      ((Reciprocal.Block.same 3 2 (localz z i o)).prepend H.lip).prepend P.grid.good.lip
    have E:=Reciprocal.color_bound (j:=2) (a:=1) P.grid.tint P.core P.il K
      P.grid.good.free R B₁ (by decide) X (put_cast _ _)
    have D:=Forge.cover (all_lit P W)
    norm_num only [Nat.reducePow,Nat.reduceAdd] at E D ⊢
    unfold localz at *
    omega
  apply Forge.over H (P.grid.budget.down P.grid.good (prefix_tint P.grid.tint) i) (by decide)
  have Q:Gain 3 2 (child z i) (f ∘ put i) A:=
    ⟨fun _ X _ _ Y _=>(pow_dvd_pow _ (by decide:2≤3)).trans (Z _ X _ Y),
      fun o=>gain_of_silent (H.restrict o) (fun x X d K=>V o x X d (by omega))⟩
  exact fun _ X d D t N=>Reserve.unused H.lip Q P.core D N X

end Torus.Pencil.Arbor.Depth.BranchRay.Glen
