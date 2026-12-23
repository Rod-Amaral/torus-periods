import TorusFiveArborCypressEdge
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

structure Lane (z:ℕ→ℤ) (f:ℕ→F):Prop where
  good:Feasible 3 5 13 z
  initial:Quiet 3 5 z
  tint:Tint 3 5 2 z f
  mixed:Orchard.Mixed 4 f
  openAt:∀A:F,OpenLevels 3 4 2 4 z f A

theorem Lane.row (G:Lane z f) (i l:F):
    Solid 3 3 ((f ∘ put i) ∘ put l) (f (put i (put l 0))):=by
  intro x X
  have Y:0<3^3:=by decide
  apply (G.tint.diff (put_lt i (put_lt l X)) (put_lt i (put_lt l Y))).mpr
  rw [cut_diff G.good.lip G.initial (put_lt i (put_lt l X)) (put_lt i (put_lt l Y)),
    pow_succ' _ 2]
  apply mul_dvd_mul_left
  apply cut_lip G.good.lip G.initial
  rw [dx,dx,pow_two,←mul_assoc]
  exact dvd_mul_right _ _

theorem Lane.quiet (G:Lane z f) (i l:F):Silent 3 2 4 (child (child z i) l):=by
  let A:=f (put i (put l 0))
  have V:=G.row i l
  have O:Beyond 3 3 (f ∘ put i) l A:=by
    by_contra K
    unfold Beyond at K
    push Not at K
    apply G.mixed i A
    intro x X
    obtain ⟨j,y,Y,rfl⟩:=breakdown X
    by_cases J:j=l
    · subst j;exact V _ Y
    exact K j J _ Y
  have B:=G.good.restrict i
  have D:=((G.openAt A).step G.good G.tint (G.mixed.away i A)).step B
    (G.tint.down G.good.lip i) O
  apply spareChain (B.restrict l)
  intro d K
  by_cases W:d=0
  · subst d
    refine ⟨1,one_ne_zero,?_⟩
    intro x X
    have H:=G.initial _ (put_lt i (put_lt l X)) _ (mem_units.mpr (by decide:(1:F)≠0))
    rw [load_step G.good.lip,load_step B.lip] at H
    norm_num only [Nat.reducePow]
    omega
  exact (D d (by omega) K).fill V

end Torus.Pencil.Arbor.Depth.Cypress
