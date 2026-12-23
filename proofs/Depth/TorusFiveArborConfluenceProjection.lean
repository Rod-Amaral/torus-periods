import TorusFiveArborConfluenceHigh
namespace Torus.Pencil.Arbor.Depth.Confluence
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

theorem origin27 (G:0<Matrix.rays (matrix g 3) i A r):
    ∃l:F,∃x<3^3,l≠i ∧ A-g (put l x)=r*(i-l):=by
  unfold Matrix.rays at G
  rcases (show 0<matrix g 3 (i+1) (A+r) ∨ 0<matrix g 3 (i-1) (A-r) by omega) with D|D
  · unfold matrix groupSize at D
    obtain ⟨x,X⟩:=card_pos.mp D
    obtain ⟨X,V⟩:=mem_filter.mp X
    change g (put (i+1) x)=A+r at V
    refine ⟨i+1,x,mem_range.mp X,by simp,?_⟩
    rw [V];ring
  unfold matrix groupSize at D
  obtain ⟨x,X⟩:=card_pos.mp D
  obtain ⟨X,V⟩:=mem_filter.mp X
  change g (put (i-1) x)=A-r at V
  refine ⟨i-1,x,mem_range.mp X,by simp,?_⟩
  rw [V];ring

theorem over27 (G:Bank z g) (D:10≤matrix g 3 i A) (P:Peak.Both (matrix g 3) i A)
    (R:r≠0) (W:∀u<3^3,g (put i u)=A → ∀v<3^3,g (put i v)=A →
      tint 3 4 (child z i) v-tint 3 4 (child z i) u=r*((v:F)-u)):False:=by
  obtain ⟨l,x,X,N,E⟩:=origin27 (Peak.positive P R)
  let U:=(range (3^3)).filter (fun y=>g (put i y)=A)
  have V:10≤U.card:=D
  obtain ⟨u,F₁⟩:=card_pos.mp (by omega:0<U.card)
  obtain ⟨H,C⟩:=mem_filter.mp F₁
  have B:=mem_range.mp H
  obtain ⟨K,L⟩:=aim G.color (I:=i) (L:=l) B X C rfl E N
  have J:U.image (put i)⊆range 81:=by
    intro v M
    obtain ⟨y,Y,rfl⟩:=mem_image.mp M
    exact mem_range.mpr (put_lt i (mem_range.mp (mem_filter.mp Y).1))
  have M:(U.image (put i)).card≤9:=by
    apply projection G.good.free (put_lt l X) K R L (by decide:1<4) (by decide) J
    intro v V₁
    obtain ⟨y,Y,rfl⟩:=mem_image.mp V₁
    obtain ⟨Y,Q⟩:=mem_filter.mp Y
    have H₁:=mem_range.mp Y
    have T:=G.color.down G.good.lip i
    apply Sector.transfer (j:=0) G.good.lip
    refine ⟨by simp,?_⟩
    apply tint_match (d:=4) (j:=0) (by rw [zero_add];exact (T.diff B H₁).mp (C.trans Q.symm))
      (by rw [pow_zero,one_mul])
    simpa using W _ B C _ H₁ Q
  rw [card_image_of_injective U (put_injective i)] at M
  omega

theorem warm_twelve (G:Basin z g) (U:∀l:F,matrix g 2 l A=4):
    ∀l:F,PartialPrefix 3 2 4 (child z l) (g ∘ put l) A:=by
  intro l
  have B:sumcol (matrix g 2) A=12:=by unfold sumcol;rw [U,U,U]
  rcases Zebra.rich G A B with W|⟨j,J,_⟩
  · exact Screen.warm4 G (W l).2 U
  rw [U] at J
  omega

theorem bright (G:Basin z g) (U:∀l:F,matrix g 2 l A=4) (X:x<3^3) (C:g x=A)
    (Y:y<3^3) (V:g y=A) (L:(y:F)=x):
    tint 3 4 z y=tint 3 4 z x:=by
  obtain ⟨l,u,W,rfl⟩:=breakdown X
  obtain ⟨j,v,Z,rfl⟩:=breakdown Y
  rw [put_cast,put_cast] at L
  subst j
  exact shade G.good.lip (agree_digit G.color A) (warm_twelve G U l) W C
    (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr Z,V⟩,rfl⟩)

end Torus.Pencil.Arbor.Depth.Confluence
