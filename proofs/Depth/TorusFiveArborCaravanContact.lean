import TorusFiveArborCaravanUnit
namespace Torus.Pencil.Arbor.Depth.Caravan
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
open Torus.Pencil.Arbor.Depth.Screen
open Torus.Pencil.Arbor.Depth.BranchRay.Vale
open Torus.Pencil.Arbor.Depth.BranchRay.Prism
open Zebra (pocket pocket_info pocket_size track)
variable {C₀: F} {j₀ D₀ : ℕ}
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

variable {E:F→ℕ}
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Jetty
variable {N₀ T₀ K₀ B₀:ℕ}
open Torus.Pencil.Arbor.Depth.Spire
open Torus.Pencil.Arbor.Depth.Chord
variable {U₁ U₂ U₃ : Finset ℕ} {a₀ b₀ p₀:F}

theorem line_sum (I:i≠l) (J:i≠h) (K:l≠h)
    (D:B-A=r*(l-i)) (E:C₀-A=r*(h-i)) (M:F→F→ℕ):
    Matrix.rays M l B r=M i A + M h C₀:=by
  have P:∀i l h:F,i≠l → i≠h → l≠h → (i=l+1 ∧ h=l-1) ∨ (i=l-1 ∧ h=l+1):=by decide
  unfold Matrix.rays
  rcases P _ _ _ I J K with ⟨U,V⟩|⟨U,V⟩
  · have L:B+r=A:=by rw [U] at D;linear_combination D
    have Q:B-r=C₀:=by rw [U] at D;rw [U,V] at E;linear_combination D-E
    rw [U,V,L,Q]
  have L:B-r=A:=by rw [U] at D;linear_combination D
  have Q:B+r=C₀:=by rw [U] at D;rw [U,V] at E;linear_combination D-E
  rw [U,V,L,Q,add_comm]

theorem impact (H:Feasible 3 3 n z) (Q:(q:F)=r)
    (X:Chord.Near 2 2 q z x (put l y)) (Y:Chord.Near 2 2 q z x (put l v)) (I:(y:F)≠v):
    0<wt 2 2 r ((v:ℤ)-y) (child z l v - child z l y):=by
  have K:¬(3:ℤ)^2∣(put l v:ℤ)-put l y:=by
    intro W
    have P:=Quorum.one_less (a:=1) W
    rw [pow_one] at P
    have L:((y:ℤ):F)=((v:ℤ):F):=(ZMod.intCast_eq_intCast_iff _ _ 3).mpr (by
      rw [Int.modEq_iff_dvd];exact P)
    apply I
    simpa only [Int.cast_natCast] using L
  have P:=Reciprocal.occupied (p:=3) (z:=z) (d:=2) (X.flip.follow Y) Q K (by decide:2≤3)
  rw [dx,dy H.lip,wt_step 2] at P
  omega

end Torus.Pencil.Arbor.Depth.Caravan
