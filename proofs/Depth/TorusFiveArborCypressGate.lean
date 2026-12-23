import TorusFiveArborCypressAim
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

theorem price_rule (G:Feasible 3 (a+1) n z) (S:Silent 3 a d z) (M:Room 3 a d z)
    (J:0<a) (K:n<heightIndex 3 (a+1)+(d+1)):False:=by
  apply Nat.not_le.mpr K
  apply Room.price J G
  intro t T
  by_cases D:t=d
  · subst t
    exact M
  refine ⟨1,one_ne_zero,?_⟩
  intro u U
  rw [S u U t (by omega) _ one_ne_zero]
  exact pow_pos (by decide:0<3) _


theorem price_use (G:Feasible 3 (a+1) 11 z) (S:Silent 3 a 4 z) (M:Room 3 a 4 z)
    (J:0<a) (P:heightIndex 3 (a+1)=7):False:=by
  apply price_rule G S M J
  omega

theorem price_near (G:Feasible 3 3 11 z) (S:Silent 3 2 4 z) (M:Room 3 2 4 z):False:=
  price_use G S M (by decide) Trio.three_cost

abbrev paint (z:ℕ→ℤ) (i:F):ℕ→F:=tint 3 3 z ∘ put i

structure Span (z:ℕ→ℤ) (i l:F):Prop where
  good:Feasible 3 6 14 z
  ne:l≠i
  sync:∀x<3^5,∀y<3^5,(3:ℤ)^3∣z (put l y)-z (put i x)

theorem Span.symm (G:Span z i l):Span z l i:=by
  refine ⟨G.good,G.ne.symm,?_⟩
  intro x X y Y
  rw [←neg_sub,dvd_neg] ; exact G.sync y Y x X

theorem Span.colors (G:Span z i l):Tint 3 5 2 (child z i) (paint z i):=by
  intro x X y Y
  have K:(3:ℤ)^3∣z (put i y)-z (put i x):=by
    simpa only [sub_sub_sub_cancel_left] using dvd_sub (G.sync _ X 0 (by decide)) (G.sync _ Y 0 (by decide))
  obtain ⟨u,T,W⟩:=tint_diff (p:=3) (m:=3) K
  rw [dy G.good.lip] at T
  have U:child z i y-child z i x=(3:ℤ)^2*u:=by norm_num at T ⊢;omega
  rw [U,pow_succ]
  apply Int.ModEq.mul_left'
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa [paint] using W

end Torus.Pencil.Arbor.Depth.Cypress
