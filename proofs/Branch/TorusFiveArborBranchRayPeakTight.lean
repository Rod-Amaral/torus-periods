import TorusFiveArborBranchRayPeakWeak
namespace Torus.Pencil.Arbor.Depth.BranchRay.Peak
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


set_option synthInstance.maxSize 5000
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

theorem tight:∀a b c d e f:F,let A:=tri a b c
    let B:=tri d e f
    let M:=fun j=>count (A j) (B j)
    (∀j u:F,M j u≤2) →
    (∀j u:F,0<M j u → Matrix.rays M j u 1≤3 ∧ Matrix.rays M j u 2≤3) →
    (∃r:F,r≠0 ∧ ∀j u:F,0<M j u → Matrix.rays M j u r<3) →
    (∃u:F,5≤sumcol M u) ∧ (∀r:F,r≠0 → ∃j u:F,0<M j u ∧ 2≤Matrix.rays M j u r):=by decide +kernel

theorem hit (H:Lip 3 z) (T:Tint 3 (m+1) d z f)
    (I:0<matrix f m i A) (r:F):
    ∃y<3^(m+1),Matrix.rays (matrix f m) i A r≤load (m+1) d r z y:=by
  unfold matrix at I
  obtain ⟨x,X⟩:=card_pos.mp I
  obtain ⟨Y,C⟩:=mem_filter.mp X
  have K:=cross_two (i:=i) T (mem_range.mp Y) C r
  refine ⟨_,put_lt i (mem_range.mp Y),?_⟩
  rw [load_step H]
  exact K.trans (Nat.le_add_right _ _)

theorem spread (H:Feasible 3 2 10 z) (T:Tint 3 2 3 z g)
    (Q:∀j u:F,matrix g 1 j u≤2) (Z:Room 3 1 3 z):
    (∃u:F,5≤groupSize 3 2 g u) ∧ (∀r:F,r≠0 → ∃y<3^2,2≤load 2 3 r z y):=by
  obtain ⟨a,b,K⟩:=row_data H T
  have U:=tight (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  rw [tri_eta,tri_eta] at U
  dsimp only at U
  have L (j u:F):count (a j) (b j) u=matrix (g) 1 j u:=
    congrFun (congrFun K.symm j) u
  simp only [←K,L] at U

  have J:∃r:F,r≠0 ∧ ∀j u:F,0<matrix g 1 j u → Matrix.rays (matrix g 1) j u r<3:=by
    obtain ⟨r,R,V⟩:=Z
    refine ⟨_,R,fun j u I=>?_⟩
    obtain ⟨y,Y,P⟩:=hit H.lip T I r
    exact P.trans_lt (V _ Y)
  obtain ⟨⟨u,F₁⟩,F₂⟩:=U Q (fun _ _ I=>⟨Matrix.rays_bound H T I one_ne_zero,
    Matrix.rays_bound H T I (by decide)⟩) J
  refine ⟨⟨u,by rw [matrix_sum];exact F₁⟩,fun r R=>?_⟩
  obtain ⟨j,v,W,P⟩:=F₂ r R
  obtain ⟨y,Y,B₁⟩:=hit H.lip T W r
  exact ⟨_,Y,P.trans B₁⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
