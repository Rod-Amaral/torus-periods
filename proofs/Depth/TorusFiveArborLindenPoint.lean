import TorusFiveArborLindenChoose
namespace Torus.Pencil.Arbor.Depth.Linden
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
open Torus.Pencil.Arbor.Depth.Fibre
open Torus.Pencil.Arbor.Depth.Wave
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.Pillar
variable {C₀ C₁ : F}
open Torus.Pencil.Arbor.Depth.Cypress

theorem Wing.quiet (G:Wing z f) (M:Orchard.Mixed 4 f) (O₀:OpenLevels 3 4 2 4 z f A) (i l:F)
    (V:Solid 3 3 ((f ∘ put i) ∘ put l) A):Silent 3 2 4 (child (child z i) l):=by
  have O:Beyond 3 3 (f ∘ put i) l A:=by
    by_contra K
    unfold Beyond at K
    push Not at K
    apply M i A
    intro x X
    obtain ⟨j,y,Y,rfl⟩:=breakdown X
    by_cases J:j=l
    · subst j;exact V _ Y
    exact K j J _ Y
  have B:=G.good.restrict i
  have D:=(O₀.step G.good G.tint (M.away i A)).step B
    (G.tint.down G.good.lip i) O
  apply spareChain (B.restrict l)
  intro d K
  by_cases W:d=0
  · subst d
    refine ⟨1,one_ne_zero,?_⟩
    intro x X
    have H:=G.initial _ (put_lt i (put_lt l X)) _ (mem_units.mpr (by decide:(1:F)≠0))
    rw [load_step G.good.lip,load_step B.lip] at H
    norm_num only [Nat.reducePow]
    omega
  exact (D d (by omega) K).fill V


theorem Wing.spread (G:Wing z f) (D₀:Orchard.Mixed 4 f) (O₀:OpenLevels 3 4 2 4 z f A) (P:PartialPrefix 3 5 4 z f A) (i:F)
    (Q:0<Matrix.matrix f 4 i A):groupSize 3 5 f A≤Matrix.matrix f 4 i A+72:=by
  obtain ⟨v,V,M⟩:=Wave.present_iff.mpr Q
  obtain ⟨l,u,U,rfl⟩:=breakdown V
  have E:f (put i (put l 0))=A:=((G.row i l u U).symm.trans M)
  unfold Matrix.matrix
  obtain ⟨x,X,W⟩:=Cypress.initial ((G.good.restrict i).restrict l) (G.quiet D₀ O₀ i l (G.constant i l (Wave.present_iff.mp ⟨u,U,M⟩)))
  have L:f (put i (put l x))=A:=(G.row i l x X).trans E
  have K:=Groups.price_step G.good.lip P (i:=i) (put_lt l X) L 3
  have H:=Flow.late (Lip.sub G.good.lip i) l 3 x 3 4
  rw [Flow.need_three,Flow.need_three] at H
  have J:=Reserve.upper G.good (D:=4) (b:=3) rfl (put_lt i (put_lt l X))
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at J K H
  omega


theorem Wing.star (G:Wing z f) (D₀:Orchard.Mixed 4 f) (O₀:OpenLevels 3 4 2 4 z f A) (J:54≤Matrix.matrix f 4 i A)
    (P:0<Matrix.matrix f 4 (i+1) A) (Q:0<Matrix.matrix f 4 (i-1) A):
    ¬ PartialPrefix 3 5 4 z f A:=by
  intro V
  have E:=G.spread D₀ O₀ V _ P
  have W:=G.portion (i-1) A
  rw [row_sum (i:=i) 4 _ A zero_ne_one] at E
  unfold Matrix.matrix at *
  omega


end Torus.Pencil.Arbor.Depth.Linden
