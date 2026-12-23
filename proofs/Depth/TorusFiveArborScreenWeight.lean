import TorusFiveArborScreenPattern
namespace Torus.Pencil.Arbor.Depth.Screen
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

def price (z:ℕ→ℤ) (x q y:ℕ):ℕ:=
   ∑s∈range (3^2),if partner 3 4 4 (q+3^2*s) z x y then 1 else 0

theorem quota (H:Feasible 3 4 12 z) (X:x<3^4) (R:(q:F)≠0):
    ∑ y∈range (3^4),price z x q y≤9:=by
  unfold price
  rw [sum_comm]
  apply le_trans (b:=∑_s∈range (3^2),1)
  · apply sum_le_sum
    intro s _
    rw [←card_filter]
    apply card_le_one.mpr
    intro u U v V
    obtain ⟨U,PU⟩:=mem_filter.mp U
    obtain ⟨V,PV⟩:=mem_filter.mp V
    have N:((q+3^2*s:ℕ):F)≠0:=by
      push_cast
      rw [show (9:F)=0 by decide]
      simpa using R
    exact unique_hit H.free X N (mem_range.mp U) (mem_range.mp V) PU PV
  simp

theorem ticket (J:j<2) (E:Exact 3 j ((y:ℤ)-x)) (M:Meets 3 4 q z x y (j+2)):
    3^j≤price z x q y:=by
  have N:x≠y:=by rintro rfl;exact E.2 (by simp)
  have D:price z x q y=Sheaf.band 3 2 (4+2) ((y:ℤ)-x) (Sheaf.residual 3 4 q ((y:ℤ)-x) (z y-z x)):=by
    simp only [price,Sheaf.band,Sheaf.translate,partner,ne_eq,show ¬x=y from N,not_false_eq_true,true_and,show 2+2=4 by decide]
  have K:(3:ℤ)^(4+2+j)∣Sheaf.residual 3 4 q ((y:ℤ)-x) (z y-z x):=by
    rw [Sheaf.residual,←neg_sub _ (z y-z x),dvd_neg,show 4+2+j=j+2+4 by omega]
    exact Int.modEq_iff_dvd.mp M
  obtain ⟨v,V⟩:=K
  rw [pow_add _ (4+2),mul_assoc] at V
  rw [D,band_value V,Shear.gcd_at (prime 3) J E.1 E.2,Nat.cast_pow,Nat.cast_ofNat,
    ite_eq_left (dvd_mul_right _ _)]

end Torus.Pencil.Arbor.Depth.Screen
