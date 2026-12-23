import TorusFiveArborShuttleUniform
namespace Torus.Pencil.Arbor.Depth.Shuttle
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
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 32000000
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Pillar
open Torus.Pencil.Arbor.Depth.Shoal
variable {b₁' b₂' t₁ t₂: F} {u₄:ℤ}

def Clean (m d:ℕ) (z:ℕ→ℤ) (U:Finset ℕ):Prop:=
  ∀v∈U,∀w∈U,∀r:F,r≠0 → wt (m+1) d r ((w:ℤ)-v) (z w-z v)=0

theorem stronger (Q:Clean m d z U) (X:x∈U) (Y:y∈U)
    (K:k≤m) (E:Exact 3 k ((y:ℤ)-x)) (D:(3:ℤ)^(k+d)∣z y-z x):
    (3:ℤ)^(k+1+d)∣z y-z x:=by
  by_contra Z
  obtain ⟨r,R,V⟩:=Pure.sign E D Z
  have B:=Q _ X _ Y r R
  rw [wt_exact _ _ (by omega:k<m+1) E,ite_eq_left V] at B
  exact (by positivity:0<(3:ℕ)^k).ne' B

theorem level (Q:Clean m d z U) (X:x∈U) (Z:variedAt m U x)
    (A:∀y∈U,(3:ℤ)^(1+d)∣z y-z x)
    (K:0<k) (L:k≤m+1) (Y:y∈U) (D:(3:ℤ)^k∣(y:ℤ)-x):
    (3:ℤ)^(k+d)∣z y-z x:=by
  induction k,K using Nat.le_induction generalizing y with
  | base=>exact A _ Y
  | succ k K ih=>
    have H:=ih (by omega) Y ((pow_dvd_pow _ (by omega:k≤k+1)).trans D)
    obtain ⟨u,W,E⟩:=Z k K (by omega)
    have J:=ih (by omega) W E.1
    have V:=stronger Q X W (by omega) E J
    have C:Exact 3 k ((u:ℤ)-y):=by
      constructor
      · simpa only [sub_sub_sub_cancel_right] using
          dvd_sub E.1 ((pow_dvd_pow _ (by omega:k≤k+1)).trans D)
      intro P
      exact E.2 (by simpa only [sub_add_sub_cancel] using dvd_add P D)
    have B:=(stronger Q Y W (by omega) C
      (by simpa only [sub_sub_sub_cancel_right] using dvd_sub J H))
    simpa only [sub_sub_sub_cancel_left] using dvd_sub V B

end Torus.Pencil.Arbor.Depth.Shuttle
