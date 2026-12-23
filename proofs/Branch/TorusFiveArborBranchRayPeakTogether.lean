import TorusFiveArborBranchRayPeakProfile
namespace Torus.Pencil.Arbor.Depth.BranchRay.Peak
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


theorem gather (H:Lip 3 z)
    (P:PartialPrefix 3 (m+1) d z f A) (Q:PartialPrefix 3 m d (child z i) (f ∘ put i) A)
    (N:0<groupSize 3 m (f ∘ put i) A)
    (D:∀r:F,r≠0 → ∀x<3^(m+1),f x=A → load (m+1) d r z x<groupSize 3 m (f ∘ put i) A):
    PartialPrefix 3 (m+1) (d+1) z f A:=by
  obtain ⟨y,Y⟩:=card_pos.mp N
  obtain ⟨Y,C⟩:=mem_filter.mp Y
  have E:=mem_range.mp Y
  have K (x:ℕ) (X:x<3^(m+1)) (W:f x=A):(3:ℤ)^(d+1)∣z (put i y)-z x:=by
    obtain ⟨l,u,U,rfl⟩:=breakdown X
    by_cases J:l=i
    · subst l
      rw [dy H,pow_succ']
      exact mul_dvd_mul_left _ (Q _ U W _ E C)
    by_contra V
    obtain ⟨r,R,M⟩:=Halves.slope P (Ne.symm J) U E W C V
    exact (D _ R _ (put_lt l U) W).not_ge (Halves.mass_cost (Ne.symm J) U E C Q le_rfl M H)
  intro x X W u U J
  have :=dvd_sub (K _ X W) (K _ U J)
  rwa [sub_sub_sub_cancel_left] at this

def Below (z:ℕ→ℤ) (g:ℕ→F) (A:F):Prop:=
  ∀r:F,r≠0 → ∀x<3^3,g x=A → 3*load 3 4 r z x<groupSize 3 3 g A

theorem Below.bound (Q:Below z g A) (H:Lip 3 z) (L:groupSize 3 3 g A≤18)
    (R:r≠0) (X:x<3^2) (C:g (put i x)=A):load 2 4 r (child z i) x<2:=by
  have K:=Q r R _ (put_lt i X) C
  rw [load_step H] at K
  omega

theorem Basin.gather (G:Basin z g) (M:Mixed g) (D:4≤matrix g 2 i A)
    (P:Both (matrix g 2) i A) (T:PartialPrefix 3 2 4 (child z i) (g ∘ put i) A)
    (Q:Below z g A) (L:groupSize 3 3 g A≤18):
    PartialPrefix 3 2 5 (child z i) (g ∘ put i) A:=by
  obtain ⟨j,J,V⟩:=(G.table M i).2.2 _ D
  have H:=G.good.restrict i
  have K:=G.grow P V
  have F₁:groupSize 3 1 ((g ∘ put i) ∘ put j) A=2:=J
  apply Peak.gather H.lip T K (by omega)
  intro r R x X C
  exact F₁ ▸ Q.bound G.good.lip L R X (i:=i) C

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
