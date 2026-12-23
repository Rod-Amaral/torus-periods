import TorusFiveArborAtriumDirection
namespace Torus.Pencil.Arbor.Depth.Atrium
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
open Torus.Pencil.Arbor.Depth.Bower
variable {C₀ C₁ : F}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.BranchRay
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {v₂:F→F→ℕ}

-- Adapted from TorusFiveArborBranchRayTileFive for a row with two exterior colors.
theorem tri_build54 (G:Pane z f A B i l x) (Y:uniform54 (matrix (Matrix.next z i) 2)):
    ∃u v e,BranchRay.Tile.Rows54 (Matrix.next z i) u v e:=by
  obtain ⟨u,v,N,M⟩:=Y
  have P (h:F):matrix (Matrix.next z i) 2 h u=5:=by rw [M,ite_eq_left rfl]
  have Q (h:F):matrix (Matrix.next z i) 2 h v=4:=by rw [M,ite_eq_right N.symm,ite_eq_left rfl]
  have J (h:F):∃e:F,(∀k:F,k≠e → matrix (Matrix.next z i ∘ put h) 1 k u=2) ∧
      matrix (Matrix.next z i ∘ put h) 1 e v=2:=by
    obtain ⟨a,b,K⟩:=row_data (G.good.restrict h) (G.color.down G.good.lip h)
    have D:=BranchRay.Tile.single54 (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
    rw [tri_eta,tri_eta] at D
    dsimp only at D
    have L (j u:F):count (a j) (b j) u=matrix (Matrix.next z i ∘ put h) 1 j u:=
      congrFun (congrFun K.symm j) u
    simp only [←K,L] at D
    exact D (G.rows h).2.1 u v (by rw [←matrix_sum];exact P h) (by rw [←matrix_sum];exact Q h)
  choose e H D using J
  exact ⟨u,v,e,N,P,H,D⟩


-- Adapted from TorusFiveArborBranchRayTileEdge for a row with two exterior colors.
theorem tri_edge (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (D:BranchRay.Tile.Rows54 (Matrix.next z i) U₀ V E₀) (L:U₀-V=r*(h₁-h₀))
    (Y:y∈BranchRay.Tile.part (Matrix.next z i) h₀ (E₀ h₀) V) (W:BranchRay.Tile.At (Matrix.next z i) h₁ U₀ w):
    ∃q:ℕ,(q:F)=r ∧ BranchRay.Tile.Walk z i l x q y ∧ BranchRay.Tile.Along z i q E₀ h₁ h₀ w y:=by
  obtain ⟨q,Q,T,C⟩:=tri_start G R E (BranchRay.Tile.part_info Y).1
  refine ⟨q,Q,T,?_⟩
  have N:h₀≠h₁:=by
    intro N
    rw [N,sub_self,mul_zero] at L
    exact D.diff (sub_eq_zero.mp L)
  obtain ⟨k,K⟩:=tri_locate G (BranchRay.Tile.part_info Y).1 W.lt (by rw [Q];exact R:(q:F)≠0) (h:=h₁)
    (by rw [Q,BranchRay.Tile.part_index Y,(BranchRay.Tile.part_info Y).2.1,W.color,L])
  have B₁:=tri_small G N C Y W.lt W.index W.color K
  unfold lowerg at B₁
  rw [D.single] at B₁
  have S:k=E₀ h₁:=by by_contra Z;rw [D.pairs _ _ Z] at B₁;omega
  rw [S] at K
  have J:=Int.ModEq.sub K (self_slot Y z i q)
  rw [sub_sub_sub_cancel_right,←mul_sub,sub_sub_sub_cancel_right] at J
  exact J

end Torus.Pencil.Arbor.Depth.Atrium
