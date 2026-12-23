import TorusFiveArborBranchRayFernClump
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last


def Chunk (m d N:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∃U:Finset ℕ,N≤U.card ∧ (∀x∈U,x<3^m ∧ f x=A) ∧
    ∀x∈U,∀y∈U,(3:ℤ)^d∣z y-z x

def dye (f g:ℕ→F) (A B:F) (x:ℕ):F:=if f x=A ∧ g x=B then 1 else 0

theorem dye_one (f g:ℕ→F) (A B:F) (x:ℕ):dye f g A B x=1 ↔ f x=A ∧ g x=B:=by simp [dye]

theorem dye_row (f g:ℕ→F) (A B i:F) (m:ℕ):
    matrix (dye f g A B) m i 1=stripe m f g A i B:=by
  unfold matrix groupSize stripe band pocket
  rw [filter_image,card_image_of_injective _ (put_injective i),filter_filter]
  simp only [Function.comp_apply,dye_one]

theorem chunk (P:PartialPrefix 3 (m+1) d z f A)
    (V:N≤stripe m f (tint 3 d z) A 0 B+stripe m f (tint 3 d z) A 1 B+stripe m f (tint 3 d z) A 2 B):
    Chunk (m+1) (d+1) N z f A:=by
  let g:=dye f (tint 3 d z) A B
  have K:N≤groupSize 3 (m+1) g 1:=by
    rw [matrix_sum,sumcol]
    simp only [g,dye_row];exact V
  refine ⟨_,K,?_,?_⟩
  · intro x X
    obtain ⟨X₁,C⟩:=mem_filter.mp X
    exact ⟨mem_range.mp X₁,((dye_one _ _ _ _ _).mp C).1⟩
  intro x X y Y
  obtain ⟨X₁,C⟩:=mem_filter.mp X
  obtain ⟨Y₁,D⟩:=mem_filter.mp Y
  obtain ⟨C,E⟩:=(dye_one _ _ _ _ _).mp C
  obtain ⟨D,F₁⟩:=(dye_one _ _ _ _ _).mp D
  exact equal_tint (P _ (mem_range.mp X₁) C _ (mem_range.mp Y₁) D) (F₁.trans E.symm)

theorem Chunk.stripe (V:Chunk m d N (child z i) (f ∘ put i) A) (H:Lip 3 z) (P:0<N):
    ∃B:F,N≤Fern.stripe m f (tint 3 d z) A i B:=by
  obtain ⟨U,L,D,K⟩:=V
  obtain ⟨x,X⟩:=card_pos.mp (P.trans_le L)
  refine ⟨tint 3 d z (put i x),L.trans ?_⟩
  rw [←card_image_of_injective U (put_injective i)]
  apply card_le_card
  intro w W
  obtain ⟨y,Y,rfl⟩:=mem_image.mp W
  have E:(3:ℤ)^(d+1)∣z (put i y)-z (put i x):=by
    rw [dy H,pow_succ']
    exact mul_dvd_mul_left _ (K x X y Y)
  refine mem_filter.mpr ⟨?_,Pure.z_tint ((pow_dvd_pow _ (show d≤d+1 by omega)).trans E) E⟩
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr (D _ Y).1,(D _ Y).2⟩,rfl⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
