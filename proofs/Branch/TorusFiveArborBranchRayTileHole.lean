import TorusFiveArborBranchRayTileTotal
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

theorem sparse (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (D:Rows (Matrix.next z i) a₁ a₂ E₀) (L:α+r*h₀=a₁ h₀) (N:h≠h₀):
    α+r*h≠a₁ h:=by
  intro K
  apply avoid_tall G R E N _ (D.tall h) (D.tall h₀)
  rw [←L,←K];ring

theorem hole (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (D:Rows (Matrix.next z i) a₁ a₂ E₀)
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
    rw [show c h=_ from D.shape _ _ _,shape441,ite_eq_right (sparse G R E D L N),K]
    split <;> simp
  by_cases W:α+r*h=a₂ h
  · have U:α+r*o≠a₂ o:=by
      intro U
      exact M (J (by dsimp only;rw [←W,←U];ring))
    have O:1≤c o:=by
      rw [show c o=_ from D.shape _ _ _,shape441,ite_eq_right (sparse G R E D L V),ite_eq_right U]
      split <;> decide
    rw [ite_eq_left W] at B₁
    omega
  rw [ite_eq_right W] at B₁
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
