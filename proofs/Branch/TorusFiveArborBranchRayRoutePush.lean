import TorusFiveArborBranchRayRouteRegular
namespace Torus.Pencil.Arbor.Depth.BranchRay.Route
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


theorem Crown.three (G:Crown z g A) (R:r≠0) (X:x<3^2)
    (C:ink 4 z g A U₀ (put i x)=1):load 2 3 r (child z i) x<3:=by
  have K:=limit G.basin.good G.basin.color R X (mark_iff.mp C).1
  norm_num only [Nat.reducePow] at K
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;>
    have :=G.reg i <;>omega

theorem Crown.four (G:Crown z g A) (R:r≠0) (X:x<3^2)
    (C:ink 4 z g A U₀ (put i x)=1):load 2 4 r (child z i) x<2:=by
  have K:=G.below r R _ (put_lt i X) (mark_iff.mp C).1
  rw [load_step G.basin.good.lip,G.size] at K
  omega

theorem Crown.push (G:Crown z g A) (D:3≤table 2 4 z g A i U₀):
    let f:=ink 4 z g A U₀
    ∃y<3^2,f (put i y)=1 ∧ table 2 4 z g A i U₀ +1≤need 2 2 5 (child z i) y:=by
  intro f
  rw [G.down] at D
  obtain ⟨h,J⟩:=((G.trace i).2 (G.limited i)).1 U₀ D
  have H:=G.basin.good
  have L:groupSize 3 1 ((f ∘ put i) ∘ put h) 1=2:=by
    unfold f;rw [ink_down];exact J
  have K:PartialPrefix 3 2 4 (child z i) (f ∘ put i) 1:=by
    unfold f;rw [ink_down];exact mark_prefix (G.basin.color.down H.lip i) A U₀
  have W:=trio_push (H.restrict i).lip K (fun _ R _ X C=>G.three R X C) h
  have V:PartialPrefix 3 2 5 (child z i) (f ∘ put i) 1:=
    Peak.gather (H.restrict i).lip K W (by rw [L];decide)
      (fun _ R _ X C=>by rw [L];exact G.four R X C)
  have Z:=trio_push (H.restrict i).lip V
    (fun _ R _ X C=>(G.four R X C).trans (by decide)) h
  obtain ⟨y,Y,C,A₁⟩:=first_bill ((H.restrict i).restrict h).lip Z L
  have B₁:=price_step (H.restrict i).lip V (i:=h) Y C 2
  rw [L] at B₁
  refine ⟨_,put_lt h Y,C,?_⟩
  change groupSize 3 2 (f ∘ put i) 1+1≤_
  norm_num only [Nat.reduceAdd] at B₁;omega

theorem Crown.pay (G:Crown z g A) (D:3≤table 2 4 z g A i U₀):
    let M:=table 2 4 z g A
    ∃y<3^3,g y=A ∧ sumcol M U₀+2*M i U₀+3≤need 3 2 5 z y:=by
  intro M
  obtain ⟨y,Y,C,V⟩:=G.push D
  have K:=price_step G.basin.good.lip (mark_prefix G.basin.color A U₀) (i:=i) Y C 2
  refine ⟨_,put_lt i Y,(mark_iff.mp C).1,?_⟩
  unfold M;rw [sum_table]
  unfold table matrix at V ⊢
  norm_num only [Nat.reduceAdd] at K ⊢
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Route
