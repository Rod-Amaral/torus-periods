import TorusFiveArborBranchRayPeakMono
namespace Torus.Pencil.Arbor.Depth.BranchRay.Peak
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


theorem three_labels (f:ℕ→F) (m:ℕ) (A:F) (R:r≠0):
    groupSize 3 m f A+groupSize 3 m f (A+r)+groupSize 3 m f (A-r)=3^m:=by
  exact (all_orders (groupSize 3 m f) A _ _ (by simp [R]) (by simp [R])
    ((show ∀A r:F,r≠0→A+r≠A-r by decide) A r R)).trans (col_sum _ _)

theorem Basin.out (G:Basin z g) (M:Mixed g) (S:Solid 3 2 (g ∘ put i) A):False:=by
  have K:=G.restrict_full M S
  rw [row_sum (i:=i) 2 g A zero_ne_one,full_size S] at K
  norm_num only [Nat.reducePow] at K
  let B:=g (put (i+1) 0)
  have D:0<groupSize 3 2 (g ∘ put (i+1)) B:=card_pos.mpr
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by decide),rfl⟩⟩
  let r:=B-A
  have R:r≠0:=sub_ne_zero.mpr (by intro V;rw [V] at D;omega)
  have P:=Matrix.rays_bound G.good G.color (i:=i+1) (A:=B) D R
  unfold Matrix.rays matrix at P
  rw [(show ∀i:F,i+1+1=i-1 by decide) i,add_sub_cancel_right,
    show B+r=A-r by unfold r;exact (show ∀a b:F,b+(b-a)=a-(b-a) by decide) A B,
    show B-r=A by unfold r;ring,full_size S] at P
  have Q:=three_labels (g ∘ put (i-1)) 2 A R
  rw [show A+r=B by unfold r;ring] at Q
  norm_num only [Nat.reducePow] at P Q
  have V:Solid 3 2 (g ∘ put (i-1)) B:=Groups.enough (by norm_num;omega)
  have L:=G.restrict_full M V
  rw [row_sum (i:=i) 2 g B zero_ne_one,full_size V] at L
  norm_num only [Nat.reducePow] at L;omega

theorem Basin.extra (G:Basin z g) (M:Mixed g) (i A:F):
    Beyond 3 2 g i A:=by
  by_contra K
  unfold Beyond at K
  push Not at K
  exact G.out M (i:=i+1) (A:=A) fun y Y=>K _ (by simp) _ Y

theorem Basin.solid (G:Basin z g) (M:Mixed g)
    (S:Solid 3 1 ((g ∘ put i) ∘ put h) A):
    Prefix 3 1 4 (child (child z i) h):=by
  have H:=G.good.restrict i
  have T:=G.color.down G.good.lip i
  have V:=H.restrict h
  have P:Prefix 3 1 2 (child (child z i) h):=
    fun x X y Y=>((T.down H.lip h).diff X Y).mp ((S _ X).trans (S _ Y).symm)
  obtain ⟨l,L,w,W,C⟩:=beyond_three (fun K=>G.out M (i:=i) K) S
  have Z:=mono V P ((T.open_at H L W C).fill S)
  obtain ⟨o,O,u,U,E⟩:=G.extra M i A
  obtain ⟨r,R,D⟩:=G.color.open_at G.good O U E
  apply mono V Z
  refine ⟨r,R,fun x X=>?_⟩
  have J:=D _ (put_lt h X) (S _ X)
  rw [load_step H.lip] at J
  norm_num at J ⊢;omega

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
