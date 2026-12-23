import TorusFiveArborCypressClash
namespace Torus.Pencil.Arbor.Depth.Cypress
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
open Torus.Pencil.Arbor.Depth.Fibre
open Torus.Pencil.Arbor.Depth.Wave
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.Pillar
variable {C₀ C₁ : F}

def Covers (f:ℕ→F) (A:F) := ∀B:F,B≠A→Present 3 5 f B

theorem Span.low (G:Span z i l) (W:Covers (paint z l) A) (h:F):
    Low (child (child z i) h) (paint z i ∘ put h) A 3:=by
  intro x X C r R
  have B:A+r*(l-i)≠A:=by
    simp [mul_ne_zero R (sub_ne_zero.mpr G.ne)]
  have K:=G.hit R (put_lt h X) C (W _ B)
  rw [load_step (G.good.restrict i).lip] at K
  omega

theorem Lane.low (G:Lane z f) (D:Binary 5 f A B) (E:A≠B) (i:F):
    Low (child z i) (f ∘ put i) A 2:=by
  have P (h:F):0<Matrix.matrix f 4 h B:=by
    apply Wave.present_iff.mp
    have V:=G.mixed h A
    unfold Solid at V
    push Not at V
    obtain ⟨x,X,Q⟩:=V
    exact ⟨x,X,(D _ (put_lt h X)).resolve_left Q⟩
  intro x X C r R
  have K:=Peak.limit G.good G.tint R X (i:=i) (A:=A) C
  have T:0<Matrix.rays (Matrix.matrix f 4) i A r:=by
    unfold Matrix.rays
    rcases (show ∀A B r:F,A ≠ B → r ≠ 0 → A + r = B ∨ A - r = B by decide) A B r E R with L|L
    · rw [L];exact add_pos_of_pos_of_nonneg (P _) (Nat.zero_le _)
    rw [L];exact add_pos_of_nonneg_of_pos (Nat.zero_le _) (P _)
  norm_num only [Nat.reducePow] at K
  omega

theorem smaller (H:Lip 3 z) (P:PartialPrefix 3 5 4 z f A) (i:F):
    PartialPrefix 3 4 3 (child z i) (f ∘ put i) A:=by
  intro x X C y Y L
  have Q:=P _ (put_lt i X) C _ (put_lt i Y) L
  rw [dy H,pow_succ'] at Q
  exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp Q

end Torus.Pencil.Arbor.Depth.Cypress
