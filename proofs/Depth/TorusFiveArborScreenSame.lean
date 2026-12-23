import TorusFiveArborScreenWeight
namespace Torus.Pencil.Arbor.Depth.Screen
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

open Zebra (pocket pocket_info pocket_size)
theorem Tight.pocket_count (G:Tight z g A) (i:F):(Zebra.pocket 2 g A i).card=4:=by
  rw [pocket_size,(G.four i).1]

theorem Tight.common (G:Tight z g A) (X:x∈Zebra.pocket 2 g A i) (Y:y∈Zebra.pocket 2 g A i):
    (3:ℤ)^6∣z y-z x:=by
  obtain ⟨u,U,rfl⟩:=mem_image.mp X
  obtain ⟨v,V,rfl⟩:=mem_image.mp Y
  obtain ⟨U,C⟩:=mem_filter.mp U
  obtain ⟨V,D⟩:=mem_filter.mp V
  rw [dy G.basin.good.lip,pow_succ']
  exact mul_dvd_mul_left _ (G.deep i _ (mem_range.mp U) C _ (mem_range.mp V) D)

theorem same_input (R:(q:F)≠0) (X:Meets 3 4 q z x y 2) (Y:Meets 3 4 q z x w 2)
    (K:(3:ℤ)^6∣z w-z y):(↑(3:ℕ):ℤ)^2∣(w:ℤ)-y:=by
  obtain ⟨b,B,M⟩:=Tree.solve (X.flip.trans Y)
  rw [B,show 6=4+2 by decide,pow_add] at K
  have E:(↑(3:ℕ):ℤ)^2∣b:=
    (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)^4≠0)).mp K
  obtain ⟨v,V⟩:=Tree.inv R 2
  have W:=V.mul_right ((w:ℤ)-y)
  rw [one_mul,mul_right_comm] at W
  exact W.dvd_iff.mp (dvd_mul_of_dvd_left (M.dvd_iff.mp E) _)

theorem Tight.sparse (G:Tight z g A) (R:(q:F)≠0) (x:ℕ) (i:F):
    ((Zebra.pocket 2 g A i).filter (fun y=>Meets 3 4 q z x y 2)).card≤2:=by
  let V:=(Zebra.pocket 2 g A i).filter (fun y=>Meets 3 4 q z x y 2)
  by_cases W:V.Nonempty
  · obtain ⟨u,U⟩:=W
    obtain ⟨U,C⟩:=mem_filter.mp U
    obtain ⟨a,L,rfl⟩:=mem_image.mp U
    have Q:V⊆(Matrix.setOf (g ∘ put i) A (a:F)).image (put i):=by
      intro v V₁
      obtain ⟨P,M⟩:=mem_filter.mp V₁
      obtain ⟨b,B,rfl⟩:=mem_image.mp P
      have K:=same_input R C M (G.common (mem_image_of_mem _ L) (mem_image_of_mem _ B))
      rw [dx,pow_succ',mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0),
        pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast] at K
      obtain ⟨B,D⟩:=mem_filter.mp B
      obtain ⟨l,c,V₂,rfl⟩:=breakdown (mem_range.mp B)
      rw [put_cast] at K
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr V₂,by rw [K];exact D⟩,
        by rw [K]⟩,rfl⟩
    refine le_trans (card_le_card Q) (le_trans card_image_le ?_)
    rw [Matrix.size]
    exact (G.basin.table (Summit.mixed G.basin) i).2.1 _ _
  change V.card≤2
  rw [not_nonempty_iff_eq_empty.mp W,card_empty]
  decide

end Torus.Pencil.Arbor.Depth.Screen
