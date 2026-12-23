import TorusFiveArborBranchRayRouteGain
namespace Torus.Pencil.Arbor.Depth.BranchRay.Route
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


def ink (d:ℕ) (z:ℕ→ℤ) (g:ℕ→F) (A u:F) (x:ℕ):F:=
  if g x=A ∧ tint 3 d z x=u then 1 else 0

def table (m d:ℕ) (z:ℕ→ℤ) (g:ℕ→F) (A i u:F):ℕ:=
  matrix (ink d z g A u) m i 1

theorem mark_iff:ink d z g A U₀ x=1 ↔ g x=A ∧ tint 3 d z x=U₀:=by simp [ink]

theorem ink_down (z:ℕ→ℤ) (g:ℕ→F) (d:ℕ) (i A u:F):
    ink (d+1) z g A u ∘ put i=ink d (child z i) (g ∘ put i) A u:=by
  funext x;simp only [ink,Function.comp_apply,Mesh.tint_child]

theorem sum_table (z:ℕ→ℤ) (g:ℕ→F) (m d:ℕ) (A u:F):
    sumcol (table m d z g A) u=groupSize 3 (m+1) (ink d z g A u) 1:=by
  rw [matrix_sum];rfl

theorem table_down (z:ℕ→ℤ) (g:ℕ→F) (m d:ℕ) (i A u:F):
    table (m+1) (d+1) z g A i u=sumcol (table m d (child z i) (g ∘ put i) A) u:=by
  unfold table matrix
  rw [ink_down]
  exact matrix_sum _ _ _

theorem table_size (z:ℕ→ℤ) (g:ℕ→F) (m d:ℕ) (i A:F):
    table m d z g A i 0+table m d z g A i 1+table m d z g A i 2=matrix g m i A:=by
  unfold table matrix groupSize
  rw [card_filter,card_filter,card_filter,card_filter,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  simp only [Function.comp_apply,mark_iff]
  by_cases K:g (put i y)=A
  · rcases Torus.Pencil.Trio.cases3 (tint 3 d z (put i y)) with J|J|J <;>
      simp only [K,J] <;> decide
  simp [K]

theorem mark_prefix (T:Tint 3 m d z g) (A u:F):
    PartialPrefix 3 m (d+2) z (ink (d+1) z g A u) 1:=by
  intro x X C y Y E
  obtain ⟨C,J⟩:=mark_iff.mp C
  obtain ⟨E,W⟩:=mark_iff.mp E
  exact equal_tint ((T.diff X Y).mp (C.trans E.symm)) (W.trans J.symm)

theorem mark_mono (I:table m d z g A i U₀=matrix g m i A)
    (X:x<3^m) (C:g (put i x)=A):ink d z g A U₀ (put i x)=1:=by
  let V:=(range (3^m)).filter fun y=>g (put i y)=A
  let W:=(range (3^m)).filter fun y=>ink d z g A U₀ (put i y)=1
  have B₁:W⊆V:=by
    intro w K
    obtain ⟨Q,D⟩:=mem_filter.mp K
    exact mem_filter.mpr ⟨Q,(mark_iff.mp D).1⟩
  have E:W=V:=eq_of_subset_of_card_le B₁ I.ge
  have P:x∈W:=by rw [E];exact mem_filter.mpr ⟨mem_range.mpr X,C⟩
  exact (mem_filter.mp P).2

end Torus.Pencil.Arbor.Depth.BranchRay.Route
