import TorusFiveArborConfluenceConsensus
namespace Torus.Pencil.Arbor.Depth.Confluence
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

theorem compare (T:PartialPrefix 3 (m+1) d z f A) (X:x<3^(m+1)) (C:f x=A) (r:F):
    (track m f (tint 3 d z) A r x).card≤load (m+1) d r z x:=by
  calc
    _ = ∑_∈track m f (tint 3 d z) A r x,1:=by simp
    _ ≤ ∑y∈track m f (tint 3 d z) A r x,wt (m+1) d r ((y:ℤ)-x) (z y-z x):=by
      apply sum_le_sum
      intro y Y
      obtain ⟨Y,L,N,P⟩:=mem_filter.mp Y
      have E:Exact 3 0 ((y:ℤ)-x):=by
        refine ⟨by simp,?_⟩
        rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
        simpa [eq_comm] using N
      have Q:matchAt 3 d 0 r ((y:ℤ)-x) (z y-z x):=by
        apply tint_match (d:=d) (j:=0) (by rw [zero_add];exact (T _ X C _ (mem_range.mp Y) L)) (by rw [pow_zero,one_mul])
        simpa using P
      rw [wt_exact _ _ (by omega:0<m+1) E,ite_eq_left Q]
      exact le_rfl
    _ ≤ _:=sum_le_sum_of_subset (filter_subset _ _)


def mark (d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A B:F) (x:ℕ):F:=
  if f x=A ∧ tint 3 d z x=B then 0 else 1

theorem marked (z:ℕ→ℤ) (f:ℕ→F) (x d:ℕ) (A B:F):
    mark d z f A B x=0 ↔ f x=A ∧ tint 3 d z x=B:=by simp [mark]

theorem nested (P:PartialPrefix 3 (m+1) d z f A) (B:F):
    PartialPrefix 3 (m+1) (d+1) z (mark d z f A B) 0:=by
  intro x X C y Y D
  obtain ⟨E,W⟩:=(marked _ _ _ _ _ _).mp C
  obtain ⟨J,M⟩:=(marked _ _ _ _ _ _).mp D
  exact equal_tint (P _ X E _ Y J) (M.trans W.symm)

theorem shade (H:Lip 3 z) (P:PartialPrefix 3 (m+1) d z f A)
    (Q:PartialPrefix 3 m d (child z i) (f ∘ put i) A) (X:x<3^m) (C:f (put i x)=A)
    (Y:y∈pocket m f A i):
    tint 3 d z y=tint 3 d z (put i x):=by
  obtain ⟨w,W,rfl⟩:=mem_image.mp Y
  obtain ⟨W,V⟩:=mem_filter.mp W
  exact z_tint (P _ (put_lt i X) C _ (put_lt i (mem_range.mp W)) V)
    (by rw [dy H,pow_succ'];exact mul_dvd_mul_left _ (Q _ X C _ (mem_range.mp W) V))

end Torus.Pencil.Arbor.Depth.Confluence
