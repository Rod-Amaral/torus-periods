import TorusFiveArborLindenWall
namespace Torus.Pencil.Arbor.Depth.Linden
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
open Torus.Pencil.Arbor.Depth.Fibre
open Torus.Pencil.Arbor.Depth.Wave
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.Pillar
variable {C₀ C₁ : F}
open Torus.Pencil.Arbor.Depth.Cypress

theorem half (H:Feasible 3 (a+1) n z) (P:Prefix 3 (a+1) d z)
    (J:4≤a+1) (K:n≤2*(a+1)+2+d) (R:r≠0):
    ∃x<3^(a+1),3^a≤2*load (a+1) d r z x:=
  H.half (by omega) P (K.trans (Nat.add_le_add_right (Fuse.Arbor.ternaryLower J) _)) R

theorem Wing.cap (G:Wing z f) (V:Solid 3 4 (f ∘ put i) A) (R:r≠0):
    Matrix.rays (Matrix.matrix f 4) i A r≤39:=by
  have P:Prefix 3 4 2 (child z i):=by
    intro x X y Y
    exact ((G.tint.down G.good.lip i).diff X Y).mp ((V x X).trans (V y Y).symm)
  obtain ⟨x,X,L⟩:=half (G.good.restrict i) P (by decide) (by decide) R
  have B:=Peak.limit G.good G.tint R X (i:=i) (A:=A) (V x X)
  norm_num only [Nat.reducePow,Nat.reduceAdd] at B L
  omega

theorem Wing.major (G:Wing z f) (V:Solid 3 4 (f ∘ put i) A):
    189≤groupSize 3 5 f A:=by
  obtain ⟨B,J⟩:=G.heavy (i+1)
  obtain ⟨C,K⟩:=G.heavy (i-1)
  have E:B=A:=by
    by_contra N
    have H:=G.cap V (sub_ne_zero.mpr N)
    unfold Matrix.rays at H
    rw [add_sub_cancel] at H
    omega
  have D:C=A:=by
    by_contra N
    have H:=G.cap V (sub_ne_zero.mpr (Ne.symm N))
    unfold Matrix.rays at H
    rw [sub_sub_cancel] at H
    omega
  subst B C
  rw [row_sum (i:=i) 4 _ A zero_ne_one,full_size V]
  unfold Matrix.matrix at J K
  omega

end Torus.Pencil.Arbor.Depth.Linden
