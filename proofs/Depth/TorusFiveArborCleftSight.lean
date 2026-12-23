import TorusFiveArborReciprocalReverse
import TorusFiveArborBranchRayRouteConclusion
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

theorem inside (H:Lip 3 z) (T:Tint 3 5 4 z f) (S:Solid 3 4 (f ∘ put i) A):
    Prefix 3 4 4 (child z i):=by
  intro x X y Y
  have E:=(T.diff (put_lt i X) (put_lt i Y)).mp ((S _ X).trans (S _ Y).symm)
  rw [dy H,pow_succ'] at E
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp E

theorem edge (H:Feasible 3 5 13 z) (T:Tint 3 5 4 z f)
    (S:Solid 3 4 (f ∘ put i) A) (V:Visible 3 4 f i A)
    (R:r≠0) (X:x<3^4):
    load 4 4 r (child z i) x<27:=by
  obtain ⟨l,L,y,Y,E⟩:=V r R
  have K:=anchor_count T (i:=i) X (S _ X) L (r:=r) (U₀:=f (put l y))
    (by linear_combination -E)
  have D:0<groupSize 3 4 (f ∘ put l) (f (put l y)):=card_pos.mpr
    ⟨y,mem_filter.mpr ⟨mem_range.mpr Y,rfl⟩⟩
  have P:=load_any (d:=4) H.free (put_lt i X) R
  rw [load_step H.lip] at P
  norm_num at P;omega


theorem image_le (G:Feasible 3 5 13 z) (T:Tint 3 5 4 z f)
    (S:Solid 3 4 (f ∘ put i) A) (W₁:Visible 3 4 f i A)
    (C:Tint 3 4 4 (child z i) g) (R:r≠0)
    (Q:U⊆range 81)
    (V:∀u∈U,∀v∈U,g v-g u=r*((v:F)-u)):
    U.card≤27:=by
  by_cases Z:U.Nonempty
  · obtain ⟨u,F₁⟩:=Z
    have H:=mem_range.mp (Q F₁)
    obtain ⟨l,L₁,y,Y,E⟩:=W₁ r R
    obtain ⟨K,L⟩:=aim T (I:=i) (L:=l) H Y (S _ H) rfl E L₁
    have D:U.image (put i)⊆range 243:=by
      intro v W
      obtain ⟨y,Y,rfl⟩:=mem_image.mp W
      exact mem_range.mpr (put_lt (a:=4) i (mem_range.mp (Q Y)))
    rw [←card_image_of_injective U (put_injective i)]
    apply projection G.free (put_lt (a:=4) l Y) K R L (by decide:1<5) (by decide) D
    intro v W
    obtain ⟨y,Y,rfl⟩:=mem_image.mp W
    exact Sector.transfer G.lip i ⟨by simp,line_match C H
      (mem_range.mp (Q Y)) (V u F₁ y Y)⟩
  rw [not_nonempty_iff_eq_empty.mp Z]
  decide


end Torus.Pencil.Arbor.Depth.Cleft
