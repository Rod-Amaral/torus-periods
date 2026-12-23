import TorusFiveArborAtriumPane
namespace Torus.Pencil.Arbor.Depth.Atrium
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
open Torus.Pencil.Arbor.Depth.Bower
variable {C₀ C₁ : F}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.BranchRay
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}

-- Adapted from TorusFiveArborBranchRayMatrixRows for a row with two exterior colors.
theorem Pane.rows (G:Pane z f A B i l x) (h:F):
    let g:=BranchRay.Matrix.next z i ∘ put h
    label (matrix (BranchRay.Matrix.next z i) 2 h)∈BranchRay.Matrix.labels ∧ (∀j u:F,matrix g 1 j u≤2) ∧
      (∀u:F,4≤sumcol (matrix g 1) u → ∃j:F,matrix g 1 j u=2 ∧ 0<BranchRay.Matrix.rays (matrix g 1) j u 1 ∧ 0<BranchRay.Matrix.rays (matrix g 1) j u 2):=by
  intro g
  have H:=G.good.restrict h
  have T:=G.color.down G.good.lip h
  obtain ⟨a,b,K⟩:=row_data H T
  have U:=Matrix.rows (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  rw [tri_eta,tri_eta] at U
  dsimp only at U
  have L (j u:F):count (a j) (b j) u=matrix (BranchRay.Matrix.next z i ∘ put h) 1 j u:=
    congrFun (congrFun K.symm j) u
  simp only [←K,L] at U
  have V:matrix (BranchRay.Matrix.next z i) 2 h=sumcol (matrix g 1):=funext (matrix_sum g 1)
  rw [V]
  apply U
  intro j u I
  refine ⟨rays_bound H T I one_ne_zero,rays_bound H T I (by decide),?_⟩
  intro Q
  rw [←matrix_sum]
  exact G.trio (h:=h) (o:=j) (Groups.enough Q)


-- Adapted from TorusFiveArborBranchRayMatrixProjection for a row with two exterior colors.
theorem Pane.image_le (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (Q:U⊆range 27)
    (V:∀u∈U,∀v∈U,BranchRay.Matrix.next z i v-BranchRay.Matrix.next z i u=r*((v:F)-u)):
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

theorem Pane.diagonal_le (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)) (h:F):
    diagonal (matrix (BranchRay.Matrix.next z i) 2) h r ≤9:=by
  let g:=BranchRay.Matrix.next z i
  have K:groupSize 3 3 (fun x:ℕ=>g x-r*x) h≤9:=by
    apply G.image_le R E (filter_subset _ _)
    intro u U v V
    have P:=sub_eq_iff_eq_add.mp (mem_filter.mp U).2
    have Q:=sub_eq_iff_eq_add.mp (mem_filter.mp V).2
    change g v-g u=r*((v:F)-u)
    rw [P,Q];ring
  rw [row_sum (i:=0) 2 _ _ (by decide:(0:F)≠1),zero_add,show (0:F)-1=2 by decide,
    BranchRay.Matrix.tilt_size,BranchRay.Matrix.tilt_size,BranchRay.Matrix.tilt_size,mul_zero,add_zero,mul_one,
    show h+r*2=h-r from by rw [show (2:F)= -1 by decide];ring,←add_assoc] at K
  exact K

theorem Pane.lines (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)) (h:F):
    diagonal (matrix (BranchRay.Matrix.next z i) 2) h r =9:=by
  have :=diagonal_sum (matrix (BranchRay.Matrix.next z i) 2) R (fun j=>col_sum (BranchRay.Matrix.next z i ∘ put j) 2)
  have :=G.diagonal_le R E 0;have :=G.diagonal_le R E 1;have :=G.diagonal_le R E 2
  rcases Torus.Pencil.Trio.cases3 h with rfl|rfl|rfl <;> omega


-- Adapted from TorusFiveArborBranchRayMatrixTable for a row with two exterior colors.
theorem Pane.table (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)):
    let M:=matrix (BranchRay.Matrix.next z i) 2
    (∀j u:F,2≤M j u → 9≤M j u + BranchRay.Matrix.rays M j u (-r)) ∧
    ((∀j u:F,M j u=M 0 u) ∨ (∀u:F,sumcol M u=9) ∨
      ∃u:F,sumcol M u=11 ∧ ∀v:F,v≠u → sumcol M v=8):=by
  have K:=Matrix.table _ (G.rows 0).1 _ (G.rows 1).1 _ R
  rw [read_back (M:=matrix (BranchRay.Matrix.next z i) 2) (fun j=>col_sum (BranchRay.Matrix.next z i ∘ put j) 2)
    (G.lines R E)] at K
  exact K (G.rows 2).1 fun _ _ I=>rays_bound G.good G.color I (neg_ne_zero.mpr R)

end Torus.Pencil.Arbor.Depth.Atrium
