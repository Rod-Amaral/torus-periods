import TorusFiveArborBranchRayMeshTrio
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

def pieces (z:ℕ→ℤ) (f:ℕ→F) (A u:F):Finset ℕ:=
  (range 9).filter fun y=>f y=A ∧ tint 3 2 z y=u

def segment (f:ℕ→F) (A i:F):Finset ℕ:=band 3 1 f i A

theorem segment_size (f:ℕ→F) (A i:F):(segment f A i).card=groupSize 3 1 (f ∘ put i) A:=
  band_card i A

theorem segment_in (X:x∈segment f A i):x<3^2 ∧ f x=A ∧ (x:F)=i:=by
  obtain ⟨u,U,rfl⟩:=mem_image.mp X
  obtain ⟨Y,C⟩:=mem_filter.mp U
  exact ⟨put_lt i (mem_range.mp Y),C,put_cast _ _⟩

theorem color_in (H:Lip 3 z)
    (Q:PartialPrefix 3 1 2 (child z i) (f ∘ put i) A) (X:x∈segment f A i)
    (Y:y∈segment f A i):tint 3 2 z y=tint 3 2 z x:=by
  obtain ⟨u,U,rfl⟩:=mem_image.mp X
  obtain ⟨v,V,rfl⟩:=mem_image.mp Y
  obtain ⟨X,C⟩:=mem_filter.mp U
  obtain ⟨Y,W⟩:=mem_filter.mp V
  have P:(3:ℤ)^3∣z (put i v)-z (put i u):=by
    rw [dy H,pow_succ']
    exact mul_dvd_mul_left _ (Q _ (mem_range.mp X) C _ (mem_range.mp Y) W)
  exact z_tint ((pow_dvd_pow _ (by decide:2≤3)).trans P) P

theorem segment_color (H:Lip 3 z)
    (Q:PartialPrefix 3 1 2 (child z i) (f ∘ put i) A) (X:x∈segment f A i):
    segment f A i⊆pieces z f A (tint 3 2 z x):=by
  intro y Y
  exact mem_filter.mpr ⟨mem_range.mpr (segment_in Y).1,(segment_in Y).2.1,color_in H Q X Y⟩

theorem no_three (H:Feasible 3 2 (n+1) z) (T:Tint 3 2 1 z f)
    (Q:groupSize 3 2 f A=6) (L:∀u:F,(pieces z f A u).card=2) (i:F):
    groupSize 3 1 (f ∘ put i) A≤2:=by
  by_contra! P
  have S:Solid 3 1 (f ∘ put i) A:=Groups.enough (by omega)
  have D:PartialPrefix 3 1 2 (child z i) (f ∘ put i) A:=
    fun x X _ y Y _=>quiet_triple H T Q S _ X _ Y
  rw [←segment_size] at P
  obtain ⟨u,U⟩:=card_pos.mp (lt_of_lt_of_le (by decide:0<2) P.le)
  have K:=card_le_card (segment_color H.lip D U)
  rw [L] at K
  omega

theorem all_two (H:Feasible 3 2 (n+1) z) (T:Tint 3 2 1 z f)
    (Q:groupSize 3 2 f A=6) (L:∀u:F,(pieces z f A u).card=2) (i:F):
    groupSize 3 1 (f ∘ put i) A=2:=by
  have V:=no_three H T Q L
  rw [row_sum (i:=i) 1 _ _ (by decide:(0:F)≠1)] at Q
  have :=V i;have :=V (i+1);have :=V (i-1)
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
