import TorusFiveArborBranchRayPrismCounts
namespace Torus.Pencil.Arbor.Depth.BranchRay.Prism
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
open Torus.Pencil.Arbor.Depth.BranchRay.Route
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {C:F}


def place (i h:F):ℕ:=put i h.val

def spots (g:ℕ→F) (A i h:F):Finset ℕ:=
  ((range 3).filter fun y=>g (put i (put h y))=A).image (fun y=>put i (put h y))

theorem place_mod (i h:F):(place i h:F)=i:=put_cast _ _

theorem place_add (i h:F):(place i h:ℤ)=i.val+3*(h.val:ℤ):=by simp [place,put]

theorem spots_card (g:ℕ→F) (A i h:F):
    (spots g A i h).card=matrix (g ∘ put i) 1 h A:=
  card_image_of_injective _ ((put_injective i).comp (put_injective h))

theorem spots_mem (Y:y∈spots g A i h):
    y<3^3 ∧ g y=A ∧ (y:F)=i ∧ (3:ℤ)^2∣(y:ℤ)-place i h:=by
  obtain ⟨v,V,rfl⟩:=mem_image.mp Y
  obtain ⟨V,C⟩:=mem_filter.mp V
  refine ⟨put_lt i (put_lt h (mem_range.mp V)),C,put_cast _ _,?_⟩
  rw [place,dx,pow_succ',pow_one]
  apply mul_dvd_mul_left
  rw [←show ((3:ℕ):ℤ)=3 by rfl,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
  simp [put_cast]

theorem exists_trio (Q:0<matrix (g ∘ put i) 1 h A):∃y:ℕ,y∈spots g A i h:=by
  rw [←spots_card] at Q;exact card_pos.mp Q

theorem separate (N:i≠l):Disjoint (spots g A i h) (spots g B l e):=by
  apply disjoint_left.mpr
  intro y Y W
  exact N ((spots_mem Y).2.2.1.symm.trans (spots_mem W).2.2.1)

end Torus.Pencil.Arbor.Depth.BranchRay.Prism
