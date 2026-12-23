import TorusFiveArborBranchRayTileSqueeze
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tile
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

structure Rows54 (g:ℕ→F) (u v:F) (e:F→F):Prop where
  diff:u≠v
  five:∀h:F,matrix g 2 h u=5
  pairs:∀h k:F,k≠e h → matrix (g ∘ put h) 1 k u=2
  single:∀h:F,matrix (g ∘ put h) 1 (e h) v=2

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem single54:∀a b c d e f:F,let A:=tri a b c
    let B:=tri d e f
    let M:=fun j=>count (A j) (B j)
    (∀j u:F,M j u≤2) →
    ∀u v:F,sumcol M u=5 → sumcol M v=4 →
      ∃e:F,(∀k:F,k≠e → M k u=2) ∧ M e v=2:=
  by decide +kernel

theorem build54 (G:Clan z f A B i l x) (Y:uniform54 (matrix (Matrix.next z i) 2)):
    ∃u v e,Rows54 (Matrix.next z i) u v e:=by
  obtain ⟨u,v,N,M⟩:=Y
  have P (h:F):matrix (Matrix.next z i) 2 h u=5:=by rw [M,ite_eq_left rfl]
  have Q (h:F):matrix (Matrix.next z i) 2 h v=4:=by rw [M,ite_eq_right N.symm,ite_eq_left rfl]
  have J (h:F):∃e:F,(∀k:F,k≠e → matrix (Matrix.next z i ∘ put h) 1 k u=2) ∧
      matrix (Matrix.next z i ∘ put h) 1 e v=2:=by
    obtain ⟨a,b,K⟩:=row_data (G.good.restrict h) (G.color.down G.good.lip h)
    have D:=single54 (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
    rw [tri_eta,tri_eta] at D
    dsimp only at D
    have L (j u:F):count (a j) (b j) u=matrix (Matrix.next z i ∘ put h) 1 j u:=
      congrFun (congrFun K.symm j) u
    simp only [←K,L] at D
    exact D (G.rows h).2.1 u v (by rw [←matrix_sum];exact P h) (by rw [←matrix_sum];exact Q h)
  choose e H D using J
  exact ⟨u,v,e,N,P,H,D⟩

theorem Rows54.point (D:Rows54 g U₀ V E₀) (h:F):∃w:ℕ,At g h U₀ w:=by
  obtain ⟨w,W⟩:=chosen (D.pairs h (E₀ h+1) (by simp))
  exact ⟨w,(part_info W).1,part_index W,(part_info W).2.1⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
