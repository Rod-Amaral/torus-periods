import TorusFiveArborLindenGroup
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

theorem Wing.force (G:Wing z f) (C:F) (N:A≠B)
    (J:54≤Matrix.matrix f 4 (i+1) A) (L:54≤Matrix.matrix f 4 (i-1) B)
    (P:0<Matrix.matrix f 4 i C):C=A ∨ C=B:=by
  by_contra! R
  have E:=Matrix.rays_bound G.good G.tint P (sub_ne_zero.mpr R.1.symm)
  have K:C-(A-C)=B:=(show ∀A B C:F,A ≠ B → C ≠ A → C ≠ B → C-(A-C)=B by decide)
    A B C N R.1 R.2
  unfold Matrix.rays at E
  rw [add_sub_cancel,K] at E
  omega

theorem Wing.twins (G:Wing z f) (D₀:Orchard.Mixed 4 f) (N:A≠B) (J:54≤Matrix.matrix f 4 i A)
    (L:54≤Matrix.matrix f 4 (i+1) B) (M:54≤Matrix.matrix f 4 (i-1) B):
    Spot f:=by
  obtain ⟨C,V,Z⟩:=G.extra D₀ (i+1) B
  obtain ⟨D,W,Y⟩:=G.extra D₀ (i-1) B
  have R:i+1+1=i-1:=(show ∀i:F,i+1+1=i-1 by decide) i
  have S:i-1-1=i+1:=(show ∀i:F,i-1-1=i+1 by decide) i
  have Q:C=A:=(G.force C (i:=i+1) N.symm (by rw [R];exact M)
    (by rw [add_sub_cancel_right];exact J) Z).resolve_left V
  have T:D=A:=(G.force D (i:=i-1) N (by rw [sub_add_cancel];exact J)
    (by rw [S];exact L) Y).resolve_right W
  subst C D
  exact ⟨i,A,B,N,J,Z,Y,by omega,by omega⟩


theorem Wing.choice (G:Wing z f) (D₀:Orchard.Mixed 4 f):Spot f:=by
  obtain ⟨A,H⟩:=G.heavy 0
  obtain ⟨B,J⟩:=G.heavy 1
  obtain ⟨C,K⟩:=G.heavy 2
  by_cases L:A=B
  · subst B
    by_cases M:C=A
    · subst C
      obtain ⟨U,N,P⟩:=G.extra D₀ 0 A
      obtain ⟨V,R,Q⟩:=G.extra D₀ 1 A
      obtain ⟨W,S,T⟩:=G.extra D₀ 2 A
      have E:U=V ∨ U=W ∨ V=W:=(show ∀A U V W:F,U ≠ A → V ≠ A → W ≠ A →
        U=V ∨ U=W ∨ V=W by decide) A U V W N R S
      have H₀:0<Matrix.matrix f 4 0 A:=by omega
      have J₀:0<Matrix.matrix f 4 1 A:=by omega
      have K₀:0<Matrix.matrix f 4 2 A:=by omega
      rcases E with E|E|E
      · subst V;exact ⟨2,A,U,N.symm,K,H₀,J₀,P,Q⟩
      · subst W;exact ⟨1,A,U,N.symm,J,K₀,H₀,T,P⟩
      subst W;exact ⟨0,A,V,R.symm,H,J₀,K₀,Q,T⟩
    exact G.twins D₀ M K H J
  by_cases M:C=A
  · subst C
    exact G.twins D₀ (Ne.symm L) J K H
  by_cases P:C=B
  · subst C
    exact G.twins D₀ L H J K
  exact False.elim ((G.force C (i:=2) L H J (lt_of_lt_of_le (by decide:0<54) K)).elim M P)


end Torus.Pencil.Arbor.Depth.Linden
