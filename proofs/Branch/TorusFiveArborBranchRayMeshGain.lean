import TorusFiveArborBranchRayMeshDelta
namespace Torus.Pencil.Arbor.Depth.BranchRay.Mesh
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

theorem mass_at (L:l≠i) (Y:y<3^m) (J:f (put l y)=A)
    (Z:PartialPrefix 3 m d (child z l) (f ∘ put l) A)
    (V:matchAt 3 d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x))) (H:Lip 3 z):
    groupSize 3 m (f ∘ put l) A≤mass 3 m d z i x r l:=by
  rw [mass,←card_filter]
  apply card_le_card
  intro w W
  exact mem_filter.mpr ⟨(mem_filter.mp W).1,L,band_slope H Z le_rfl Y J V _ (mem_image_of_mem _ W)⟩

theorem twice {x₀:ℕ} (G:Clan z f A B i l x) (X:At (Matrix.next z i) h₀ V x₀)
    (Y:At (Matrix.next z i) h₁ V y) (W:At (Matrix.next z i) h₂ V w)
    (N:h₁≠h₀) (L:h₂≠h₀) (J:h₁≠h₂)
    (D:matchAt 3 4 0 r ((y:ℤ)-x₀) (child z i y-child z i x₀))
    (E:matchAt 3 4 0 r ((w:ℤ)-x₀) (child z i w-child z i x₀)):
    num z i h₁ V+num z i h₂ V≤load 3 4 r (child z i) x₀:=by
  obtain ⟨a,u,U,rfl⟩:=breakdown X.lt
  obtain ⟨b,v,P,rfl⟩:=breakdown Y.lt
  obtain ⟨c,t,T,rfl⟩:=breakdown W.lt
  have K:=X.index;have M:=Y.index;have F₁:=W.index
  rw [put_cast] at K M F₁
  subst a
  subst b
  subst c
  rw [load_step G.good.lip]
  apply le_trans _ (Nat.le_add_right _ _)
  apply (Nat.add_le_add (mass_at N P Y.color (G.agreed h₁ V) D G.good.lip)
    (mass_at L T W.color (G.agreed h₂ V) E G.good.lip)).trans
  rw [←sum_pair J]
  exact sum_le_sum_of_subset (subset_univ _)

theorem trit_match (G:Clan z f A B i l x) (Y:At (Matrix.next z i) h V y)
    (W:At (Matrix.next z i) o V w)
    (K:tint 3 4 (child z i) w-tint 3 4 (child z i) y=r*(o-h)):
    matchAt 3 4 0 r ((w:ℤ)-y) (child z i w-child z i y):=by
  apply tint_match (d:=4) (j:=0) ((G.color.diff Y.lt W.lt).mp (Y.color.trans W.color.symm))
    (by rw [pow_zero,one_mul])
  simpa only [zero_add,Int.cast_sub,Int.cast_natCast,W.index,Y.index] using K
end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
