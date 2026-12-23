import TorusFiveArborBranchRayMatrixToll
namespace Torus.Pencil.Arbor.Depth.BranchRay.Matrix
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

theorem fan_side (M:Sector.Shield 3 (m+1) t k z f A) (H:Lip 3 z)
    (Z:PartialPrefix 3 m D (child z i) (g ∘ put i) B)
    (K:t<d) (V:d≤D) (V':d<k) (X:x<3^m) (C:f (put i x)=A) (I:g (put i x)=B) (R:r≠0):
    (fan m d r z i x).card+groupSize 3 m (g ∘ put i) B≤3^m:=by
  have E:Disjoint (fan m d r z i x) (band 3 m g i B):=by
    apply disjoint_left.mpr
    intro w W Y
    obtain ⟨u,_,rfl⟩:=mem_image.mp Y
    exact (mem_filter.mp W).2.1 (put_cast _ _)
  rw [←band_card,←card_union_of_disjoint E]
  have L:fan m d r z i x ⊆ range (3^(m+1)):=filter_subset _ _
  have P:=union_subset L (band_subset (φ:=g) i B)
  apply M d K V' r R _ (put_lt i X) C 0 (Nat.zero_lt_succ _) _ P
  intro w W
  refine ⟨by simp,?_⟩
  rcases mem_union.mp W with Y|Y
  · exact (mem_filter.mp Y).2.2
  exact band_slope H Z V X I (by simp [matchAt]) _ Y

theorem fan_hit (H:Lip 3 z) (m d x:ℕ) (i r:F):
    (fan m d r z i x).card≤Flow.toll 3 (m+1) z (put i x) d r:=by
  rw [Flow.toll,load_step H]
  apply le_trans _ (Nat.le_add_right _ _)
  apply le_trans _ (Nat.le_add_right _ _)
  rw [fan,card_filter,sum_digits]
  simp only [cross,put_cast]
  exact le_rfl

theorem slack (H:Lip 3 z) (T:Tint 3 (m+1) d z f)
    (X:x<3^m) (C:f (put i x)=A) (b:ℕ):
    groupSize 3 (m+1) f A + 3*need m b (d+2) (child z i) x +
      (Flow.toll 3 (m+1) z (put i x) (d+1) 1-(fan m (d+1) 1 z i x).card) +
      (Flow.toll 3 (m+1) z (put i x) (d+1) 2-(fan m (d+1) 2 z i x).card) ≤
      groupSize 3 m (f ∘ put i) A + need (m+1) (b+1) (d+1) z (put i x):=by
  have E:=decompose T X C b
  have F₁:=fan_hit H m (d+1) x i 1
  have F₂:=fan_hit H m (d+1) x i 2
  have D:=Flow.late H i m x b (d+2)
  rw [Flow.need_three,Flow.need_three] at D
  change laterSum b m (d+2) z i x + _≤_ at D
  rw [flow_parts,show d+1+1=d+2 from rfl]
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
