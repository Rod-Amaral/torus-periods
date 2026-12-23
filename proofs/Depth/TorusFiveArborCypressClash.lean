import TorusFiveArborCypressJoin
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

def Low (z:ℕ→ℤ) (f:ℕ→F) (A:F) (d:ℕ):Prop :=
  ∀x<3^4,f x=A→∀r:F,r≠0→load 4 d r z x<27

theorem clash (H:Feasible 3 4 12 z) (T:Tint 3 4 1 z f)
    (Q:∀j:F,Silent 3 2 4 (child z j))
    (W:PartialPrefix 3 4 3 z f A ∨ Low z f A 2) (U:Low z f A 3)
    (N:l≠i) (V:Solid 3 3 (f ∘ put i) A) (B:Solid 3 3 (f ∘ put l) A):False:=by
  have E (d:ℕ) (D:d≤4) (y:ℕ) (Y:y<3^3) (u:ℕ) (X:u<3^3):
      (3:ℤ)^(d+1)∣z (put l y)-z (put l u):=by
    have R:=(Q l).decide_more (by decide) (H.restrict l) 0 _ X _ Y (by simp)
    rw [dy H.lip,pow_succ']
    exact mul_dvd_mul_left _ ((pow_dvd_pow _ D).trans R)
  have D (x:ℕ) (X:x<3^3) (y:ℕ) (Y:y<3^3):
      (3:ℤ)^3∣z (put l y)-z (put i x):=by
    rcases W with P|P
    · exact P _ (put_lt i X) (V _ X) _ (put_lt l Y) (B _ Y)
    apply advance H N Y _ (E 2 (by decide) y Y) (P _ (put_lt i X) (V _ X))
    intro u L
    exact (T.diff (put_lt i X) (put_lt l L)).mp ((V _ X).trans (B _ L).symm)
  apply apart (D:=4) H (Q i) N
  intro x X y Y
  exact advance H N Y (D x X) (E 3 (by decide) y Y) (U _ (put_lt i X) (V _ X))

end Torus.Pencil.Arbor.Depth.Cypress
