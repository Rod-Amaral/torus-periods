import TorusFiveArborBranchRayPureParent
namespace Torus.Pencil.Arbor.Depth.BranchRay.Pure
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

theorem descend (G:Node (m+3) z f A B)
    (Q:¬ConstantClass (m+4) (m+1) f)
    (X:x<3^(m+4)) (P:∀(y:ℕ),y<3^(m+4)→(3:ℤ)^(m+2)∣(y:ℤ)-x→f y=A):False:=by
  induction m generalizing z f x with
  | zero=>
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    have H:=G.down (available G Q) i
    apply collapse H (fun W=>Q (W.up (i:=i))) (outside G Q i) U
    intro w W K
    apply P _ (put_lt i W)
    rw [dx,pow_succ']
    exact mul_dvd_mul_left _ K
  | succ m ih=>
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    have H:=G.down (available G Q) i
    apply ih H (fun W=>Q (W.up (i:=i))) U
    intro w W K
    apply P _ (put_lt i W)
    rw [dx,pow_succ']
    exact mul_dvd_mul_left _ K

theorem twentyseven729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B):ConstantClass 6 3 f:=by
  by_contra Q
  obtain ⟨x,X,P⟩:=nine729 H T V N
  rcases V _ X with E|E
  · exact descend (m:=2) (node H T V N) Q X (fun y Y W=>(P _ Y W).trans E)
  exact descend (m:=2) (node H T V.swap N.symm) Q X (fun y Y W=>(P _ Y W).trans E)

theorem frozen_twentyseven (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B):
    ∃x:ℕ,x<729 ∧ ∀y:ℕ,y<729→(3:ℤ)^3∣(y:ℤ)-x→(3:ℤ)^6∣z y-z x:=by
  obtain ⟨x,X,W⟩:=twentyseven729 H T V N
  exact ⟨x,X,fun y Y K=>(T.diff X Y).mp (W y Y K).symm⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Pure
