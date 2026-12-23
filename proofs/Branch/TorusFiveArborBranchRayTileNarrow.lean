import TorusFiveArborBranchRayTileAvoid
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

theorem regular (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)):
    ¬unequal (matrix (Matrix.next z i) 2) r:=by
  rintro ⟨h,u,M⟩
  obtain ⟨v,V,D⟩:=(tall G h).2 u (by rw [M,ite_eq_left rfl,ite_eq_left rfl])
  let j:=h+(u-v)/r
  have K:j≠h:=by simp [j,div_ne_zero (sub_ne_zero.mpr V.symm) R]
  have F₁:matrix (Matrix.next z i) 2 j u=5:=by rw [M,ite_eq_right K,ite_eq_left rfl]
  have L:u-v=r*(j-h):=by simp only [j,add_sub_cancel_left,mul_div_cancel₀ _ R]
  exact avoid_tall G R E K.symm L D ((tall G j).1 u F₁)

theorem three_cases (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)):
    let M:=matrix (Matrix.next z i) 2
    (uniform54 M ∧ lower M r 5 ∧ lower M (-r) 5) ∨
      (cyclic441 M 0 ∧ lower M r 8 ∧ lower M (-r) 8) ∨
      (cyclic441 M r ∧ lower M r 8 ∧ lower M (-r) 8):=by
  rcases G.profile R E with H|H|H|⟨H,_⟩
  · exact Or.inl H
  · exact Or.inr (Or.inl H)
  · exact Or.inr (Or.inr H)
  exact (regular G R E H).elim
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
