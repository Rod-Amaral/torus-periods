import TorusFiveArborBranchRayTileNormal
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tile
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

variable {K:F→F} {v₂:F→ℕ}

theorem triple (g:ℕ→F) (K a:F→F):
    (∑j:F,matrix (g ∘ put j) 1 (K j) (a j))=
      (univ.biUnion fun j:F=>part g j (K j) (a j)).card:=by
  rw [card_biUnion (by intro j _ k _ N;exact part_disjoint g N _ _ _ _)]
  exact sum_congr rfl fun _ _=>(part_count _ _ _ _).symm

theorem total_at (G:Clan z f A B i l x) (Y:y<3^3)
    (Q:(q:F)≠0) (T:Bound 3 3 3 q 2 (child z i) y)
    (C:Matrix.next z i y=α+(q:F)*y)
    (W:∀j:F,At (Matrix.next z i) j (α+(q:F)*j) (v₂ j))
    (P:Slot z i q y (v₂ h) h e):
    ∃k:F→F,k h=e ∧ (∀j:F,Slot z i q y (v₂ j) j (k j)) ∧
      ∑j:F,matrix (Matrix.next z i ∘ put j) 1 (k j) (α+(q:F)*j)≤3:=by
  choose f₀ D₀ using fun j:F=>locate G Y (W j).lt Q (h:=j) (by rw [C,(W j).color];ring)
  let k:F→F:=fun j=>if j=h then e else f₀ j
  have D (j:F):Slot z i q y (v₂ j) j (k j):=by
    by_cases J:j=h
    · subst j;simpa only [k,ite_eq_left rfl] using P
    simp only [k,ite_eq_right J,D₀]
  refine ⟨k,by simp [k],D,?_⟩
  let a:F→F:=fun j=>α+(q:F)*j
  rw [triple _ k a]
  apply T 0 (by decide)
  · intro w E
    obtain ⟨j,_,V⟩:=mem_biUnion.mp E
    exact mem_range.mpr (part_info V).1
  intro w E
  obtain ⟨j,_,V⟩:=mem_biUnion.mp E
  exact ⟨by simp,lands G (W j).lt (W j).index (W j).color (D j) V⟩

theorem onto (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (D:Rows (Matrix.next z i) a₁ a₂ E₀) (α:F):
    ∃h:F,α+r*h=a₁ h:=by
  have K:Function.Injective (fun j:F=>a₁ j-r*j):=by
    intro u v J
    by_contra N
    exact avoid_tall G R E N (show a₁ v-a₁ u=r*(v-u) from by
      change a₁ u-r*u=a₁ v-r*v at J
      linear_combination -J) (D.tall u) (D.tall v)
  obtain ⟨j,T⟩:=Finite.surjective_of_injective K α
  exact ⟨j,(sub_eq_iff_eq_add.mp T).symm⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
