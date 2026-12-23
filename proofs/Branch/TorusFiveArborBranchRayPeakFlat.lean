import TorusFiveArborBranchRayPeakSolo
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

theorem Solo.image_le (G:Solo z f A B i) (R:r≠0)
    (Q:U⊆range 81)
    (V:∀u∈U,∀v∈U,sky z i v-sky z i u=r*((v:F)-u)):
    U.card≤27:=by
  by_cases Z:U.Nonempty
  · obtain ⟨u,F₁⟩:=Z
    have H:=mem_range.mp (Q F₁)
    obtain ⟨l,L₁,y,Y,E⟩:=Visible.of_common G.node.ne G.outer r R
    obtain ⟨K,L⟩:=aim G.node.tint (I:=i) (L:=l) H Y (G.all _ H) rfl E L₁
    have D:U.image (put i)⊆range 243:=by
      intro v W
      obtain ⟨y,Y,rfl⟩:=mem_image.mp W
      exact mem_range.mpr (put_lt (a:=4) i (mem_range.mp (Q Y)))
    rw [←card_image_of_injective U (put_injective i)]
    apply projection G.node.good.free (put_lt (a:=4) l Y) K R L (by decide:1<5) (by decide) D
    intro v W
    obtain ⟨y,Y,rfl⟩:=mem_image.mp W
    exact Sector.transfer G.node.good.lip i ⟨by simp,line_match G.color H
      (mem_range.mp (Q Y)) (V u F₁ y Y)⟩
  rw [not_nonempty_iff_eq_empty.mp Z]
  decide

theorem tilted (f:ℕ→F) (A r i:F):
    groupSize 3 3 ((fun x:ℕ=>f x-r*x) ∘ put i) A=groupSize 3 3 (f ∘ put i) (A+r*i):=by
  unfold groupSize
  simp only [Function.comp_apply,put_cast,sub_eq_iff_eq_add]

theorem Solo.diagonal (G:Solo z f A B i) (R:r≠0) (h:F):
    diagonal (matrix (sky z i) 3) h r ≤27:=by
  let g:=sky z i
  have K:groupSize 3 4 (fun x:ℕ=>g x-r*x) h≤27:=by
    apply G.image_le R (filter_subset _ _)
    intro u U v V
    have P:=sub_eq_iff_eq_add.mp (mem_filter.mp U).2
    have Q:=sub_eq_iff_eq_add.mp (mem_filter.mp V).2
    change g v-g u=r*((v:F)-u)
    rw [P,Q];ring
  rw [row_sum (i:=0) 3 _ _ (by decide:(0:F)≠1),zero_add,show (0:F)-1=2 by decide,
    tilted,tilted,tilted,mul_zero,add_zero,mul_one,
    show h+r*2=h-r from by rw [show (2:F)= -1 by decide];ring,←add_assoc] at K
  exact K

theorem constant_rows (P:∀r:F,r≠0 → ∀h:F,Matrix.diagonal M h r≤27)
    (Q:∀j:F,M j 0+M j 1+M j 2=27) (i l u:F):M i u=M l u:=by
  have P₁:=P 1 one_ne_zero 0;have P₂:=P 1 one_ne_zero 1;have P₃:=P 1 one_ne_zero 2
  have P₄:=P 2 (by decide) 0;have P₅:=P 2 (by decide) 1;have P₆:=P 2 (by decide) 2
  have Q₁:=Q 0;have Q₂:=Q 1;have Q₃:=Q 2
  simp only [Matrix.diagonal,zero_add,sub_self,show (0:F)-1=2 by decide,show (0:F)-2=1 by decide,
    show (1:F)+1=2 by decide,show (1:F)+2=0 by decide,show (2:F)+1=0 by decide,
    show (2:F)+2=1 by decide,show (2:F)-1=1 by decide,show (1:F)-2=2 by decide]
    at P₁ P₂ P₃ P₄ P₅ P₆
  have V (j t:F):M j t=M 0 t:=by
    rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl <;>
      rcases Torus.Pencil.Trio.cases3 t with rfl|rfl|rfl <;> omega
  exact (V _ _).trans (V _ _).symm

theorem Solo.shelf (G:Solo z f A B i) (W:∀u:F,¬Solid 3 4 (sky z i) u):
    Shelf (child z i) (sky z i):=
  ⟨G.good,G.color,G.fee,W,fun _ R _ X=>G.edge R X,
    constant_rows (fun _ R=>G.diagonal R) (fun j=>col_sum (sky z i ∘ put j) 3)⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
