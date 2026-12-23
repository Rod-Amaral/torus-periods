import TorusFiveArborBranchRayFrostFive
import TorusFiveArborCaravanConclusion
namespace Torus.Pencil.Arbor.Depth.Pillar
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

abbrev localTight (m R:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=Scaled.Tight 0 m 5 R z f A

theorem shrink (G:Node (m+1) z f A B) (M:localTight (m+1) R z f A)
    (L:R≤3*q) (Q:∀l:F,groupSize 3 (m+1) (f ∘ put l) A<3*q) (i:F):
    localTight m q (child z i) (f ∘ put i) A:=by
  intro d K W r P x X C
  rw [zero_add] at X ⊢
  by_cases E:d=m+1
  · subst d
    have H:=Duet.reset (i:=i) (q:=3*q-1) G.binary G.ne G.good G.tint (fun l _=>by
      have :=Q l;omega)
    have :=H.bound x X C r P
    have :=Q i
    omega
  unfold localTight Scaled.Tight at M
  rw [zero_add] at M
  have Y:=M _ (by omega) W r P _ (put_lt i X) C
  rw [load_step G.good.lip] at Y
  omega

theorem join_five (G:Node (m+1) z f A B) (L:m+1<5)
    (Q:∀l:F,3^(m+1)<2*groupSize 3 (m+1) (f ∘ put l) A)
    (P:∀l:F,PartialPrefix 3 (m+1) 5 (child z l) (f ∘ put l) A):
    PartialPrefix 3 (m+2) 5 z f A:=by
  have M:Sector.Shield 3 (m+2) (m+1) 5 z f A:=fun _ D K=>G.shield _ D (by omega)
  exact Sector.assemble M G.good.lip G.tint (fun l _ _ _=>Q l) P L

theorem cut {p:ℕ} (H:PartialPrefix 3 m 6 z f A) (L:p≤6):
    PartialPrefix 3 m p z f A:=fun x X C y Y E=>(pow_dvd_pow _ L).trans (H x X C y Y E)

end Torus.Pencil.Arbor.Depth.Pillar
