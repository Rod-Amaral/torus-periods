import TorusFiveArborAtriumShapes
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
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {v₂:F→F→ℕ}

variable {v₃:F→ℕ}

-- Adapted from TorusFiveArborBranchRayTileNormal for a row with two exterior colors.
theorem tri_build (G:Pane z f A B i l x) (Y:∀h u:F,matrix (Matrix.next z i) 2 h u=
    if u=E₀ h then 1 else 4):
    ∃a e:F→F,BranchRay.Tile.Rows (Matrix.next z i) a E₀ e:=by
  have K (h:F):∃a e:F,a≠E₀ h ∧ ∀j k:F,matrix (Matrix.next z i ∘ put h) 1 j k=
      shape441 a (E₀ h) e j k:=by
    obtain ⟨a,b,K⟩:=row_data (G.good.restrict h) (G.color.down G.good.lip h)
    have D:=single_table (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
    rw [tri_eta,tri_eta] at D
    dsimp only at D
    have L (j u:F):count (a j) (b j) u=matrix (Matrix.next z i ∘ put h) 1 j u:=
      congrFun (congrFun K.symm j) u
    simp only [←K,L] at D
    apply D (G.rows h).2.1 (E₀ h)
    intro u
    rw [←matrix_sum]
    exact Y h u
  choose a e H D using K
  exact ⟨a,e,H,D⟩


-- Adapted from TorusFiveArborBranchRayTileTotal for a row with two exterior colors.
theorem tri_total_at (G:Pane z f A B i l x) (Y:y<3^3)
    (Q:(q:F)≠0) (T:Bound 3 3 3 q 2 (child z i) y)
    (C:Matrix.next z i y=α+(q:F)*y)
    (W:∀j:F,BranchRay.Tile.At (Matrix.next z i) j (α+(q:F)*j) (v₃ j))
    (P:BranchRay.Tile.Slot z i q y (v₃ h) h e):
    ∃k:F→F,k h=e ∧ (∀j:F,BranchRay.Tile.Slot z i q y (v₃ j) j (k j)) ∧
      ∑j:F,matrix (Matrix.next z i ∘ put j) 1 (k j) (α+(q:F)*j)≤3:=by
  choose f₀ D₀ using fun j:F=>tri_locate G Y (W j).lt Q (h:=j) (by rw [C,(W j).color];ring)
  let k:F→F:=fun j=>if j=h then e else f₀ j
  have D (j:F):BranchRay.Tile.Slot z i q y (v₃ j) j (k j):=by
    by_cases J:j=h
    · subst j;simpa only [k,ite_eq_left rfl] using P
    simp only [k,ite_eq_right J,D₀]
  refine ⟨k,by simp [k],D,?_⟩
  let a:F→F:=fun j=>α+(q:F)*j
  rw [triple _ k a]
  apply T 0 (by decide)
  · intro w E
    obtain ⟨j,_,V⟩:=mem_biUnion.mp E
    exact mem_range.mpr (BranchRay.Tile.part_info V).1
  intro w E
  obtain ⟨j,_,V⟩:=mem_biUnion.mp E
  exact ⟨by simp,tri_lands G (W j).lt (W j).index (W j).color (D j) V⟩

theorem tri_onto (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (D:BranchRay.Tile.Rows (Matrix.next z i) a₁ a₂ E₀) (α:F):
    ∃h:F,α+r*h=a₁ h:=by
  have K:Function.Injective (fun j:F=>a₁ j-r*j):=by
    intro u v J
    by_contra N
    exact tri_avoid_tall G R E N (show a₁ v-a₁ u=r*(v-u) from by
      change a₁ u-r*u=a₁ v-r*v at J
      linear_combination -J) (D.tall u) (D.tall v)
  obtain ⟨j,T⟩:=Finite.surjective_of_injective K α
  exact ⟨j,(sub_eq_iff_eq_add.mp T).symm⟩


-- Adapted from TorusFiveArborBranchRayTileHole for a row with two exterior colors.
theorem tri_sparse (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (D:BranchRay.Tile.Rows (Matrix.next z i) a₁ a₂ E₀) (L:α+r*h₀=a₁ h₀) (N:h≠h₀):
    α+r*h≠a₁ h:=by
  intro K
  apply tri_avoid_tall G R E N _ (D.tall h) (D.tall h₀)
  rw [←L,←K];ring

theorem tri_hole (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (D:BranchRay.Tile.Rows (Matrix.next z i) a₁ a₂ E₀)
    (J:Function.Injective (fun j:F=>a₂ j-r*j))
    (L:α+r*h₀=a₁ h₀) (N:h≠h₀) {k:F→F} (K:k h=E₀ h)
    (P:∑j:F,matrix (Matrix.next z i ∘ put j) 1 (k j) (α+r*j)≤3):
    k h₀=E₀ h₀:=by
  by_contra Z
  obtain ⟨o,M,V⟩:=(show ∀u v:F,∃o:F,o≠u ∧ o≠v by decide) h h₀
  let c:F→ℕ:=fun j=>matrix (Matrix.next z i ∘ put j) 1 (k j) (α+r*j)
  have A₁:c h₀=2:=by rw [show c h₀=_ from D.shape _ _ _,shape441,ite_eq_left L,ite_eq_right Z]
  have F₁:c h₀+c h+c o≤3:=by
    rw [add_comm _ (c o),←sum_pair N.symm,←sum_insert (by simp [M,V]:o∉({h₀,h}:Finset F))]
    exact (sum_le_sum_of_subset (subset_univ _)).trans P
  have B₁:c h=if α+r*h=a₂ h then 1 else 2:=by
    rw [show c h=_ from D.shape _ _ _,shape441,ite_eq_right (tri_sparse G R E D L N),K]
    split <;> simp
  by_cases W:α+r*h=a₂ h
  · have U:α+r*o≠a₂ o:=by
      intro U
      exact M (J (by dsimp only;rw [←W,←U];ring))
    have O:1≤c o:=by
      rw [show c o=_ from D.shape _ _ _,shape441,ite_eq_right (tri_sparse G R E D L V),ite_eq_right U]
      split <;> decide
    rw [ite_eq_left W] at B₁
    omega
  rw [ite_eq_right W] at B₁
  omega

end Torus.Pencil.Arbor.Depth.Atrium
