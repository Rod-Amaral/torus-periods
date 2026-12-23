import TorusFiveArborCaravanContact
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

def slice (f:ℕ→F) (A i o:F):Finset ℕ:=(pocket 1 (f ∘ put i) A o).image (put i)

theorem slice_size (f:ℕ→F) (A i o:F):
    (slice f A i o).card=matrix (f ∘ put i) 1 o A:=by
  rw [slice,card_image_of_injective _ (Sector.put_injective i),pocket_size]

theorem slice_sub (f:ℕ→F) (A i o:F):slice f A i o⊆box f A i:=by
  intro u U
  obtain ⟨y,Y,rfl⟩:=mem_image.mp U
  exact enter (pocket_info Y).1 (pocket_info Y).2.1

theorem slice_mem (X:x∈box f A i):x∈slice f A i o ↔ ((x/3:ℕ):F)=o:=by
  obtain ⟨x,U,P,rfl⟩:=leave X
  rw [put_div]
  constructor
  · intro Y
    obtain ⟨y,Y,N⟩:=mem_image.mp Y
    rw [←Sector.put_injective _ N]
    exact (pocket_info Y).2.2
  intro V
  subst o
  apply mem_image.mpr
  refine ⟨x,mem_image.mpr ⟨x/3,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,put_self _ _⟩,rfl⟩
  rw [put_self]
  exact P

theorem slice_apart (f:ℕ→F) (A i:F) (N:o≠l):Disjoint (slice f A i o) (slice f A i l):=by
  apply disjoint_left.mpr
  intro x U V
  have K:=slice_sub _ _ _ _ U
  exact N (((slice_mem K).mp U).symm.trans ((slice_mem K).mp V))

theorem close_slice (H:Feasible 3 3 n z) (P:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A)
    (X:x∈slice f A i o) (Y:y∈slice f A i o) (q:ℕ):Chord.Near 2 2 q z x y:=by
  obtain ⟨x,K,rfl⟩:=mem_image.mp X
  obtain ⟨y,L,rfl⟩:=mem_image.mp Y
  obtain ⟨U,B,E⟩:=pocket_info K
  obtain ⟨V,C,J⟩:=pocket_info L
  apply Chord.Near.of_shared
  · have D:((3:ℕ):ℤ)∣(y:ℤ)-x:=by
      rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
      simpa only [Int.cast_natCast] using E.trans J.symm
    rw [dx,pow_succ',pow_one]
    exact mul_dvd_mul_left _ D
  rw [dy H.lip,show 2+2=3+1 by rfl,pow_succ']
  exact mul_dvd_mul_left _ (P x U B y V C)

end Torus.Pencil.Arbor.Depth.Caravan
