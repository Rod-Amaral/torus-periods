import TorusFiveArborJettyCharge
namespace Torus.Pencil.Arbor.Depth.Jetty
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
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

variable {E:F→ℕ}
open Torus.Pencil.Arbor.Depth.Orchard

theorem pair (H:Feasible 3 2 (n+1) z) (S:Solid 3 1 (f ∘ put l) A) (P:Prefix 3 1 d (child z l)):
    ∃u:F,2≤frame (d+1) z f A l u:=by
  let v:=child z l
  obtain ⟨g,T⟩:=P.tint
  obtain ⟨a,b,e,D,U⟩:=trio_pair (H.restrict l) T
  have K:2≤groupSize 3 1 g a:=by rw [U,Pure.count];simp
  obtain ⟨x,X,y,Y,N⟩:=one_lt_card.mp K
  obtain ⟨X,C⟩:=mem_filter.mp X
  obtain ⟨Y,V⟩:=mem_filter.mp Y
  have E:=z_tint (P x (mem_range.mp X) y (mem_range.mp Y))
    ((T.diff (mem_range.mp X) (mem_range.mp Y)).mp (C.trans V.symm))
  refine ⟨tint 3 d v x,one_lt_card.mpr ⟨x,mem_filter.mpr ⟨X,S _ (mem_range.mp X),?_⟩,
    y,mem_filter.mpr ⟨Y,S _ (mem_range.mp Y),?_⟩,N⟩⟩
  · exact (Mesh.tint_child z l d x).symm
  exact (Mesh.tint_child z l d y).symm.trans E

theorem double_hit (T:Lip 3 z) (P:PartialPrefix 3 2 d z f A)
    (Q:2≤bins 1 f (tint 3 d z) A i B):
    ∃x<3^1,f (put i x)=A ∧ tint 3 d z (put i x)=B ∧
      ∃r:F,1≤load 1 d r (child z i) x:=by
  obtain ⟨x,X,y,Y,N⟩:=one_lt_card.mp Q
  obtain ⟨X,C,V⟩:=mem_filter.mp X
  obtain ⟨Y,D,W⟩:=mem_filter.mp Y
  have X₁:=mem_range.mp X
  have Y₁:=mem_range.mp Y
  have E:=equal_tint (P _ (put_lt i X₁) C _ (put_lt i Y₁) D) (W.trans V.symm)
  rw [dy T,pow_succ'] at E
  exact ⟨x,X₁,C,V,unit_pair X₁ Y₁ N ((mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp E)⟩


end Torus.Pencil.Arbor.Depth.Jetty
