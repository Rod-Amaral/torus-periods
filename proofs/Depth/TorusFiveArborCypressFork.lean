import TorusFiveArborCypressLow
namespace Torus.Pencil.Arbor.Depth.Cypress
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

def Twice (f:ℕ→F) (A:F) : Prop :=
  ∃h i l:F,l≠i ∧ Solid 3 3 ((f ∘ put h) ∘ put i) A ∧ Solid 3 3 ((f ∘ put h) ∘ put l) A

theorem Lane.fork (G:Lane z f):∃A:F,Twice f A:=by
  let g:= f ∘ put (0:F)
  let a:=g (put (0:F) 0)
  let b:=g (put (1:F) 0)
  let c:=g (put (-1:F) 0)
  have V:Solid 3 3 (g ∘ put 0) a:=G.row 0 0
  have W:Solid 3 3 (g ∘ put 1) b:=G.row 0 1
  have U:Solid 3 3 (g ∘ put (-1)) c:=G.row 0 (-1)
  by_cases L:b=a
  · exact ⟨a,0,0,1,by decide,V,L ▸ W⟩
  by_cases P:c=a
  · exact ⟨a,0,0,-1,by decide,V,P ▸ U⟩
  by_cases Q:c=b
  · exact ⟨b,0,1,-1,by decide,W,Q ▸ U⟩
  exfalso
  have J:0<Matrix.matrix g 3 0 a:=by
    unfold Matrix.matrix
    rw [full_size V]
    decide
  have E:=Matrix.rays_bound (G.good.restrict 0) (G.tint.down G.good.lip 0) J (sub_ne_zero.mpr L)
  have K:a-(b-a)=c:=(show ∀a b c:F,b ≠ a → c ≠ a → c ≠ b → a-(b-a)=c by decide) a b c L P Q
  unfold Matrix.rays Matrix.matrix at E
  change groupSize 3 3 (g ∘ put (0+1)) (a+(b-a))+groupSize 3 3 (g ∘ put (0-1)) (a-(b-a))≤3^3 at E
  rw [zero_add,zero_sub,add_sub_cancel,K,full_size W,full_size U] at E
  omega

end Torus.Pencil.Arbor.Depth.Cypress
