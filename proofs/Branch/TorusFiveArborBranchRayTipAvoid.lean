import TorusFiveArborReserveTipAvoid
import TorusFiveArborBranchRayTipSupply
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tips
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
open Torus.Pencil.Arbor.Depth.Tip
variable {J L H₀:ZMod 3}

theorem safe_facts (z:ℕ→ℤ) (f:ℕ→F):SafeFacts z f:=by
  intro A B G i l h x X K S
  exact Tip.avoid G.good K S X

theorem frozen_if (H:Feasible 3 6 14 z) (T:Tint 3 6 t z f)
    (V:Binary 6 f A B) (N:A≠B) (L:HeavyFacts z f) (J₁:2≤t) (U:t≤5):
    ∃x:ℕ,x<729 ∧ ∀y:ℕ,y<729→(3:ℤ)^t∣(y:ℤ)-x→(3:ℤ)^(t+1)∣z y-z x:=by
  by_cases P:t=2
  · subst t
    obtain ⟨x,X,W⟩:=third729_aux H T V N L (safe_facts z f)
    exact ⟨x,X,fun y Y K=>(T.diff X Y).mp (W y Y K).symm⟩
  exact frozen729 H T V N (by omega) U
end Torus.Pencil.Arbor.Depth.BranchRay.Tips
