import TorusFiveArborBranchRayMatrixRows
namespace Torus.Pencil.Arbor.Depth.BranchRay.Matrix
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

theorem Clan.image_le (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (Q:U⊆range 27)
    (V:∀u∈U,∀v∈U,next z i v-next z i u=r*((v:F)-u)):
    U.card≤9:=by
  by_cases Z:U.Nonempty
  · obtain ⟨u,F₁⟩:=Z
    have H:=mem_range.mp (Q F₁)
    obtain ⟨K,L⟩:=aim G.node.tint (I:=i) (L:=l) H G.ext (G.all _ H) G.opp E G.ne
    have D:U.image (put i)⊆range 81:=by
      intro v W
      obtain ⟨y,Y,rfl⟩:=mem_image.mp W
      exact mem_range.mpr (put_lt (a:=3) i (mem_range.mp (Q Y)))
    rw [←card_image_of_injective U (put_injective i)]
    apply projection G.node.good.free (put_lt (a:=3) l G.ext) K R L (by decide:1<4) (by decide) D
    intro v W
    obtain ⟨y,Y,rfl⟩:=mem_image.mp W
    exact Sector.transfer G.node.good.lip i ⟨by simp,line_match G.color H
      (mem_range.mp (Q Y)) (V u F₁ y Y)⟩
  rw [not_nonempty_iff_eq_empty.mp Z]
  decide

theorem tilt_size (f:ℕ→F) (A r i:F):
    groupSize 3 2 ((fun x:ℕ=>f x-r*x) ∘ put i) A=groupSize 3 2 (f ∘ put i) (A+r*i):=by
  unfold groupSize
  simp only [Function.comp_apply,put_cast,sub_eq_iff_eq_add]

def diagonal (M:F→F→ℕ) (u r:F):ℕ:=M 0 u+M 1 (u+r)+M 2 (u-r)

theorem Clan.diagonal_le (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)) (h:F):
    diagonal (matrix (next z i) 2) h r ≤9:=by
  let g:=next z i
  have K:groupSize 3 3 (fun x:ℕ=>g x-r*x) h≤9:=by
    apply G.image_le R E (filter_subset _ _)
    intro u U v V
    have P:=sub_eq_iff_eq_add.mp (mem_filter.mp U).2
    have Q:=sub_eq_iff_eq_add.mp (mem_filter.mp V).2
    change g v-g u=r*((v:F)-u)
    rw [P,Q];ring
  rw [row_sum (i:=0) 2 _ _ (by decide:(0:F)≠1),zero_add,show (0:F)-1=2 by decide,
    tilt_size,tilt_size,tilt_size,mul_zero,add_zero,mul_one,
    show h+r*2=h-r from by rw [show (2:F)= -1 by decide];ring,←add_assoc] at K
  exact K

theorem col_sum (g:ℕ→F) (m:ℕ):
    groupSize 3 m g 0+groupSize 3 m g 1+groupSize 3 m g 2=3^m:=by
  unfold groupSize
  rw [card_filter,card_filter,card_filter,←sum_add_distrib,←sum_add_distrib]
  calc
    _ = ∑_∈range (3^m),1:=by
      apply sum_congr rfl
      intro w _
      exact (show ∀u:F,(if u=0 then 1 else 0)+(if u=1 then 1 else 0)+
        (if u=2 then 1 else 0)=1 by decide) (g w)
    _ = _:=by simp

theorem diagonal_sum (M:F→F→ℕ) (R:r≠0) (K:∀i:F,M i 0+M i 1+M i 2=9):
    diagonal M 0 r+diagonal M 1 r+diagonal M 2 r=27:=by
  unfold diagonal
  have :=K 0;have :=K 1;have :=K 2
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;>
    simp only [zero_add,sub_self,show (0:F)-1=2 by decide,show (0:F)-2=1 by decide,
      show (1:F)+1=2 by decide,show (1:F)+2=0 by decide,
      show (2:F)+1=0 by decide,show (2:F)+2=1 by decide,
      show (1:F)-2=2 by decide,show (2:F)-1=1 by decide] <;> omega

theorem Clan.lines (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)) (h:F):
    diagonal (matrix (next z i) 2) h r =9:=by
  have :=diagonal_sum (matrix (next z i) 2) R (fun j=>col_sum (next z i ∘ put j) 2)
  have :=G.diagonal_le R E 0;have :=G.diagonal_le R E 1;have :=G.diagonal_le R E 2
  rcases Torus.Pencil.Trio.cases3 h with rfl|rfl|rfl <;> omega
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
