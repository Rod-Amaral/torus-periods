import TorusFiveArborBranchRayRimLabel
namespace Torus.Pencil.Arbor.Depth.BranchRay.Rim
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

set_option synthInstance.maxSize 5000

theorem fixed (G:Mesh.Local z f A B) (R:r≠0) (L:Facing z f A r)
    (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀) (N:U₀≠V):
    ∀j:F,ink z i E₀ j=ink z i E₀ 0:=by
  let c:=ink z i E₀
  have K (a b:F) (J:a≠b):c a-c b≠r*(a-b):=by
    intro W
    exact avoid G L S D N (major D b) (major D a) J (on_line G S D N (major D b) (major D a) W)
  have V₁:∀u v r:F,r≠0 → u≠r*(1-0) → v≠r*(2-0) → v-u≠r*(2-1) →
      (u=0 ∧ v=0) ∨ (u= -r*1 ∧ v= -r*2):=by decide
  rcases V₁ (c 1-c 0) (c 2-c 0) r R (K 1 0 (by decide)) (K 2 0 (by decide))
      (by rw [sub_sub_sub_cancel_right];exact K 2 1 (by decide)) with ⟨P,Q⟩|⟨P,Q⟩
  · intro j
    rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl
    · rfl
    · exact sub_eq_zero.mp P
    exact sub_eq_zero.mp Q
  exfalso
  apply affine_load G S D N (neg_ne_zero.mpr R)
  intro j
  rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl
  · rw [mul_zero,sub_self]
  · exact P
  exact Q

theorem point_ink (G:Mesh.Local z f A B) (R:r≠0) (L:Facing z f A r)
    (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀) (N:U₀≠V)
    (Y:y<3^2) (C:tint 3 3 z (put i y)=U₀):
    tint 3 4 z (put i y)=ink z i E₀ 0:=by
  obtain ⟨h,u,U,rfl⟩:=breakdown Y
  let o:F:=u
  have J:o.val=u:=by rw [show o=(u:F) by rfl,ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using U:u<3)]
  rw [←J] at C ⊢
  exact (ink_eq G S D N (h:=h) (o:=o) C).trans (fixed G R L S D N h)

theorem covered (G:Mesh.Local z f A B) (R:r≠0) (L:Facing z f A r)
    (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀) (N:U₀≠V)
    (X:x∈bunch z f A i U₀) (Y:y∈bunch z f A i U₀):
    (3:ℤ)^5∣z (put i y)-z (put i x):=by
  obtain ⟨X,P,J⟩:=mem_filter.mp X
  obtain ⟨Y,Q,K⟩:=mem_filter.mp Y
  have U:=mem_range.mp X;have W:=mem_range.mp Y
  exact equal_tint (Mesh.equal_g G (put_lt (a:=2) i U) P (put_lt (a:=2) i W) Q (K.trans J.symm))
    ((point_ink G R L S D N W K).trans (point_ink G R L S D N U J).symm)
end Torus.Pencil.Arbor.Depth.BranchRay.Rim
