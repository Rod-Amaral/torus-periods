import TorusFiveArborReserveTipHeavy
import TorusFiveArborBranchRayTipDiv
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

theorem to_light (G:World 3 2 14 3 z f A B) (U:TipRound z i l h x):
    TipLight z i l h x:=by
  refine ⟨U.1,?_⟩
  have E:=(U.1 1 one_ne_zero).2
  have F₁:=(U.1 2 (by decide)).2
  have :=U.2
  have :=outside_dvd G i l h 1 x
  have :=outside_dvd G i l h 2 x
  omega

theorem heavy_facts (U:Front 4) (D₁:NoSeven) (z:ℕ→ℤ) (f:ℕ→F):HeavyFacts z f:=by
  intro A B G M i l h x X _ Q J₁ K S
  obtain ⟨L,V⟩:=heavy_aux (i:=i) (l:=l) (o:=h) U D₁ G.good G.tint M Q J₁ K S X
  exact ⟨to_light G L,V⟩

theorem third729_if (U:Front 4) (D₁:NoSeven)
    (H:Feasible 3 6 14 z) (T:Tint 3 6 2 z f)
    (V:Binary 6 f A B) (N:A≠B):ConstantClass 6 2 f:=
  third729_aux H T V N (heavy_facts U D₁ z f) (safe_facts z f)

theorem frozen729_if (U:Front 4) (D₁:NoSeven)
    (H:Feasible 3 6 14 z) (T:Tint 3 6 t z f)
    (V:Binary 6 f A B) (N:A≠B) (J₁:2≤t) (L:t≤5):
    ∃x:ℕ,x<729 ∧ ∀y:ℕ,y<729→(3:ℤ)^t∣(y:ℤ)-x→(3:ℤ)^(t+1)∣z y-z x:=
  frozen_if H T V N (heavy_facts U D₁ z f) J₁ L
end Torus.Pencil.Arbor.Depth.BranchRay.Tips
