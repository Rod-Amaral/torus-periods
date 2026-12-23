import TorusFiveArborCleftSigns
namespace Torus.Pencil.Arbor.Depth.Cleft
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

theorem intersection (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (S:Solid 3 m (f ∘ put i) A) (V:¬Visible 3 m f i A)
    (X:x<3^m) (Y:y<3^m) (L:f (put l x)≠A) (Q:f (put h y)≠A):
    l=h ∧ f (put l x)=f (put h y):=by
  unfold Visible at V
  push Not at V
  obtain ⟨r,R,K⟩:=V
  have P (j:F) (w:ℕ) (W:w<3^m) (E:f (put j w)≠A):
      i≠j ∧ f (put j w)-A=(-r)*(j-i):=by
    have I:i≠j:=by rintro rfl;exact E (S _ W)
    exact ⟨I,(by decide:∀i l A B r:F,l≠i → B≠A → r≠0 → A-B≠r*(i-l) → B-A=(-r)*(l-i))
      i j A _ r I.symm E R (K j I.symm w W)⟩
  obtain ⟨I,D⟩:=P _ _ X L
  obtain ⟨J,E⟩:=P _ _ Y Q
  by_cases Z:l=h
  · subst h
    exact ⟨rfl,by linear_combination D-E⟩
  let U₁:Finset ℕ:={put l x,put h y}
  have P₁:Reciprocal.Facing 3 (m+1) d (-r) z (Reciprocal.row m i) U₁:=by
    have C:=Reciprocal.facing T S I D
    refine ⟨C.inside,?_,C.full,?_⟩
    · intro w W
      simp only [U₁,mem_insert,mem_singleton] at W
      rcases W with rfl|rfl
      · exact put_lt _ X
      exact put_lt _ Y
    intro w W v B
    obtain ⟨b,V,rfl⟩:=mem_image.mp W
    simp only [U₁,mem_insert,mem_singleton] at B
    rcases B with rfl|rfl
    · exact Sector.aim T X (mem_range.mp V) rfl (S _ (mem_range.mp V)) D I
    exact Sector.aim T Y (mem_range.mp V) rfl (S _ (mem_range.mp V)) E J
  have M:=P₁.closed H.free (neg_ne_zero.mpr R) (y:=put l x) (w:=put h y)
    (by simp [U₁]) (by simp [U₁])
  obtain ⟨F₁,V₁⟩:=Sector.aim T Y X rfl rfl
    (show f (put h y)-f (put l x)=(-r)*(h-l) by linear_combination E-D) Z
  rw [wt_exact _ _ (by omega:0<m+1) F₁,ite_eq_left V₁,pow_zero] at M
  omega

end Torus.Pencil.Arbor.Depth.Cleft
