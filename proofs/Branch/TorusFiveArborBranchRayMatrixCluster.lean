import TorusFiveArborBranchRayMatrixLimit
namespace Torus.Pencil.Arbor.Depth.BranchRay.Matrix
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

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem cell_table : ∀a b c d e f:F,let A:=tri a b c
    let B:=tri d e f
    let M:=fun j=>count (A j) (B j)
    (∀j u:F,0<M j u → rays M j u 1≤3 ∧ rays M j u 2≤3 ∧ M j u≤2) →
    ∀u:F,0<sumcol M u →
      ∃j:F,(∀k:F,M k u≤M j u) ∧ sumcol M u≤3*M j u ∧
        (M j u≤1 ∨ (0<rays M j u 1 ∧ 0<rays M j u 2)):=by decide +kernel

theorem Clan.heavy (G:Clan z f A B i l x) (Q:0<num z i h U₀):
    let M:=matrix (lowerg z i h) 1
    ∃j:F,(∀k:F,M k U₀≤M j U₀) ∧ num z i h U₀≤3*M j U₀ ∧
      (M j U₀≤1 ∨ (0<rays M j U₀ 1 ∧ 0<rays M j U₀ 2)):=by
  intro M
  have H:=G.good.restrict h
  have T:=G.color.down G.good.lip h
  obtain ⟨a,b,K⟩:=row_data H T
  have D:=cell_table (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  rw [tri_eta,tri_eta] at D
  dsimp only at D
  have L (j u:F):count (a j) (b j) u=matrix (next z i ∘ put h) 1 j u:=
    congrFun (congrFun K.symm j) u
  simp only [←K,L] at D
  have V:num z i h U₀=sumcol M U₀:=matrix_sum _ 1 _
  rw [V] at Q ⊢
  exact D (fun j u I=>⟨rays_bound H T I one_ne_zero,rays_bound H T I (by decide),
    (G.rows h).2.1 j u⟩) U₀ Q

def setOf (g:ℕ→F) (u j:F):Finset ℕ:=((range 3).filter fun y=>g (put j y)=u).image (put j)

theorem size (g:ℕ→F) (u j:F):(setOf g u j).card=matrix g 1 j u:=
  card_image_of_injective _ (put_injective j)

theorem set_info (K:y∈setOf g U₀ e):y<3^2 ∧ g y=U₀ ∧ (y:F)=e:=by
  obtain ⟨w,W,rfl⟩:=mem_image.mp K
  obtain ⟨Y,C⟩:=mem_filter.mp W
  exact ⟨put_lt e (mem_range.mp Y),C,put_cast _ _⟩

theorem set_disjoint (N:e≠o):Disjoint (setOf g U₀ e) (setOf g U₀ o):=by
  apply disjoint_left.mpr
  intro y K L
  exact N ((set_info K).2.2.symm.trans (set_info L).2.2)
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
