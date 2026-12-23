import TorusFiveArborBranchRayRimDuo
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

def primary (i:F) (e:F→F) (j:F):ℕ:=pos i j (e j+1)

def ink (z:ℕ→ℤ) (i:F) (e:F→F) (j:F):F:=tint 3 4 z (primary i e j)

theorem major (D:Shape z i U₀ V E₀) (h:F):dot z i h (E₀ h+1)=U₀:=by
  rw [D.value,ite_eq_right (by simp)]

theorem ink_eq (G:Mesh.Local z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀):
    tint 3 4 z (pos i h o)=ink z i E₀ h:=by
  have K:=dim G S D N (major D h) F₁
  exact z_tint ((pow_dvd_pow _ (by decide:4≤5)).trans K) K

theorem on_line (G:Mesh.Local z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (F₂:dot z i l e=U₀)
    (V₁:ink z i E₀ l-ink z i E₀ h=r*(l-h)):
    matchAt 3 3 1 r ((pos i l e:ℤ)-pos i h o) (z (pos i l e)-z (pos i h o)):=by
  have P:=Mesh.equal_g G (pos_lt i h o) (S _ (put_lt h o.val_lt))
    (pos_lt i l e) (S _ (put_lt l e.val_lt)) (F₂.trans F₁.symm)
  apply tint_match (d:=3) (j:=1) P (by rw [pow_one];exact dx _ _ _)
  rw [show 1+3=4 by decide,ink_eq G S D N F₁,ink_eq G S D N F₂]
  simpa only [Int.cast_sub,Int.cast_natCast,put_cast] using V₁

theorem affine_load (G:Mesh.Local z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (R:r≠0)
    (P:∀h:F,ink z i E₀ h-ink z i E₀ 0=r*h):False:=by
  let y:=primary i E₀ 0
  let U:=tuft i 1 (E₀ 1) ∪ tuft i 2 (E₀ 2)
  have L (h:F) (J:h≠0) (w:ℕ) (W:w∈tuft i h (E₀ h)):
      3≤wt 3 3 r ((w:ℤ)-y) (z w-z y):=by
    obtain ⟨o,Y,rfl⟩:=mem_image.mp W
    have V₁:dot z i h o=U₀:=by rw [D.value,ite_eq_right (mem_erase.mp Y).1]
    have K:=on_line G S D N (major D 0) V₁ (r:=r) (by rw [sub_zero,P])
    unfold y primary
    rw [wt_exact _ _ (by decide:1<3) (pos_exact J i o (E₀ 0+1)),ite_eq_left K]
    decide
  have V₁:∑_∈U,(3:ℕ)≤load 3 3 r z y:=by
    apply le_trans _ (sum_le_sum_of_subset (f:=fun u:ℕ=>wt 3 3 r ((u:ℤ)-y) (z u-z y))
      (union_subset (tuft_small i 1 (E₀ 1)) (tuft_small i 2 (E₀ 2))))
    apply sum_le_sum
    intro w W
    rcases mem_union.mp W with W|W
    · exact L 1 (by decide) w W
    exact L 2 (by decide) w W
  rw [sum_const,card_union_of_disjoint (tuft_disjoint (by decide:(1:F)≠2) i _ _),
    tuft_size,tuft_size] at V₁
  exact (by decide:¬(2+2:ℕ)•(3:ℕ)≤3^2) (V₁.trans (load_any G.good.free
    (pos_lt i 0 (E₀ 0+1)) R))
end Torus.Pencil.Arbor.Depth.BranchRay.Rim
