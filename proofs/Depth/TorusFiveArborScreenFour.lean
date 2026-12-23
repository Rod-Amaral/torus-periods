import TorusFiveArborScreenTrio
namespace Torus.Pencil.Arbor.Depth.Screen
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

theorem tilt (G:Basin z g) (D:matrix g 2 i A=4)
    (R:r≠0) (L:7≤Matrix.rays (matrix g 2) i A r)
    (X:x<3^2) (C:g (put i x)=A) (Y:y<3^2) (V:g (put i y)=A):
    let c:=tint 3 3 (child z i)
    c y=c x ∨ c y-c x=(-r)*((y:F)-x):=by
  intro c
  by_cases J:(y:F)=x
  · exact .inl (uniform_trio G D Y V X C J)
  have Q:=Peak.limit G.good G.color R (i:=i) X C
  have P:=Matrix.ray_load (G.color.down G.good.lip i) X C r
  have K:c y-c x≠r*((y:F)-x):=by
    intro E
    have B:0<(Matrix.ray (g ∘ put i) c A r x).card:=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr Y,V,J,E⟩⟩
    unfold c at B
    norm_num only [Nat.reducePow,Nat.reduceAdd] at Q P
    omega
  by_cases E:c y=c x
  · exact .inl E
  let s:=(c y-c x)/((y:F)-x)
  have M:s≠0:=div_ne_zero (sub_ne_zero.mpr E) (sub_ne_zero.mpr J)
  have U:=div_mul_cancel₀ (c y-c x) (sub_ne_zero.mpr J)
  rcases (show ∀r s:F,r≠0 → s≠0 → s=r ∨ s= -r by decide) r s R M with W|W
  · exact (K ((congrArg (fun t:F=>t*((y:F)-x)) W.symm).trans U).symm).elim
  exact .inr ((congrArg (fun t:F=>t*((y:F)-x)) W.symm).trans U).symm

theorem gate4 (G:Basin z g) (D:matrix g 2 i A=4) (P:Peak.Both (matrix g 2) i A)
    (R:r≠0) (L:7≤Matrix.rays (matrix g 2) i A r):
    PartialPrefix 3 2 4 (child z i) (g ∘ put i) A:=by
  intro x X C y Y V
  have T:=G.color.down G.good.lip i
  apply equal_tint ((T.diff X Y).mp (C.trans V.symm))
  let c:=tint 3 3 (child z i)
  by_contra K
  have E:c y-c x=(-r)*((y:F)-x):=(tilt G D R L X C Y V).resolve_left K
  have J (v:ℕ) (W:v<3^2) (U:g (put i v)=A):c v-c x=(-r)*((v:F)-x):=by
    rcases tilt G D R L X C W U with F₁|F₁
    · rcases tilt G D R L Y V W U with F₂|F₂
      · exact (K (F₂.symm.trans F₁)).elim
      change c v-c y=_ at F₂
      linear_combination E+F₂
    exact F₁
  apply over G (le_of_eq D.symm) P (neg_ne_zero.mpr R)
  intro u U B v W M
  change c v-c u=_
  linear_combination J v W M - J u U B

end Torus.Pencil.Arbor.Depth.Screen
