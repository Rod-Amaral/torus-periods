import TorusFiveArborBranchRayPrismWindow
namespace Torus.Pencil.Arbor.Depth.BranchRay.Prism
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
open Torus.Pencil.Arbor.Depth.BranchRay.Route
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {C:F}
variable {α₀ β₀ χ₀ : ℤ}


theorem row_solid (H:Feasible 3 5 13 z) (T:Tint 3 5 4 z f)
    (Q:Flow.Budget 3 4 2 5 5 z) (S:Solid 3 4 (f ∘ put i) A):Solid 3 5 f A:=by
  intro x X
  obtain ⟨l,y,Y,rfl⟩:=breakdown X
  by_cases K:l=i
  · subst l;exact S _ Y
  by_contra Z
  let B:=f (put l y)
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr (Ne.symm Z)) (sub_ne_zero.mpr (Ne.symm K))
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm K))).symm
  have W:Window z f A B i l r:=⟨H,T,Q,S,K,⟨_,Y,rfl⟩,R,E⟩
  exact closed W.side

theorem solid729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 4 ((f ∘ put i) ∘ put h) A):Solid 3 5 (f ∘ put i) A:=by
  have W:Flow.Budget 3 5 1 6 5 z:=Flow.root_budget H (b:=1) (D:=6) rfl
  exact row_solid (H.restrict i) (T.down H.lip i) (W.down H (prefix_tint T) i) S

theorem class729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:ConstantClass 6 2 f):ConstantClass 6 1 f:=by
  obtain ⟨x,X,P⟩:=S
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  obtain ⟨h,v,V,rfl⟩:=breakdown U
  have D:Solid 3 4 ((f ∘ put i) ∘ put h) (f (put i (put h v))):=by
    intro w W
    apply P _ (put_lt i (put_lt h W))
    rw [dx,dx,pow_succ',pow_one]
    exact mul_dvd_mul_left _ (dvd_mul_right _ _)
  have K:=solid729 H T D
  exact ConstantClass.up (i:=i) ⟨_,put_lt h V,fun _ Y _=>K _ Y⟩

theorem binary729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B):ConstantClass 6 1 f:=
  class729 H T (Rim.eightyone729 H T V N)

end Torus.Pencil.Arbor.Depth.BranchRay.Prism
