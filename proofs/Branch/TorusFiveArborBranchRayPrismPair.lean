import TorusFiveArborBranchRayPrismSpots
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
variable {α₀ β₀ χ₀ : ℤ}


def Value (z:ℕ→ℤ) (g:ℕ→F) (A:F) (v:ℤ):Prop:=
  ∀x<3^3,g x=A → Int.ModEq 243 (z x) v

theorem Scene.value (G:Scene z g A B C):∃v:ℤ,Value z g A v:=by
  have K:0<groupSize 3 2 (g ∘ put (0:F)) A:=by
    change 0<matrix g 2 0 A;rw [(G.count 0).1];decide
  obtain ⟨y,Y⟩:=card_pos.mp K
  obtain ⟨Y,C₁⟩:=mem_filter.mp Y
  refine ⟨z (put (0:F) y),fun x X E=>?_⟩
  rw [Int.modEq_iff_dvd]
  exact G.first x X E _ (put_lt 0 (mem_range.mp Y)) C₁

theorem fit_change (Q:(3:ℤ)^2∣I₀-J₀) (D:Int.ModEq 243 α₀ β₀) (x q:ℕ) (u:ℤ):
    fits 3 2 3 q (I₀-x) (α₀-u) → fits 3 2 3 q (J₀-x) (β₀-u):=by
  intro K
  apply Int.ModEq.trans (D.symm.sub_right u)
  apply Int.ModEq.trans K
  rw [Int.modEq_iff_dvd,←mul_sub,sub_sub_sub_cancel_right]
  have V:(3:ℤ)^2∣J₀-I₀:=by rw [←neg_sub,dvd_neg];exact Q
  rw [mul_assoc,show 2+3=3+2 by decide,pow_add]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right V _)

def Fits (z:ℕ→ℤ) (x q:ℕ) (v:ℤ) (i h:F):Prop:=
  fits 3 2 3 q ((place i h:ℤ)-x) (v-z x)

theorem found (T:Value z g A α₀) (Y:y∈spots g A i h)
    (Q:Chord.Near 2 3 q z x y):Fits z x q α₀ i h:=
  fit_change (spots_mem Y).2.2.2 (T _ (spots_mem Y).1 (spots_mem Y).2.1) _ _ _ Q

theorem shade (T:Value z g A α₀) (Y:y∈spots g A i h)
    (Q:Fits z x q α₀ i h):Chord.Near 2 3 q z x y:=by
  have V:(3:ℤ)^2∣(place i h:ℤ)-y:=by rw [←neg_sub,dvd_neg];exact (spots_mem Y).2.2.2
  exact fit_change V (T _ (spots_mem Y).1 (spots_mem Y).2.1).symm _ _ _ Q

theorem edge (E:(x:F)≠y):Exact 3 0 ((y:ℤ)-x):=by
  refine ⟨by simp,?_⟩
  rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast]
  exact E

end Torus.Pencil.Arbor.Depth.BranchRay.Prism
