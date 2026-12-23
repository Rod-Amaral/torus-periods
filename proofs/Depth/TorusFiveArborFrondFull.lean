import TorusFiveArborFrondFix
import TorusFiveArborBarrierRate
import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth.Frond
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w D K c : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h A B C : F} {f:ℕ → F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Chain.Divide Torus.Chain.Canopy.Jump Torus.Chain.Canopy.Energy
variable {U:Finset ℕ}

open Torus.Pencil.Arbor.Depth.Fringe

variable {p:ℕ} [Fact p.Prime] {g:ℕ→ZMod p} {α:ZMod p}

theorem complete (ha:0<a) (H:n≤heightIndex p (a+1)+D)
    (E:Barren p D t (a+t+1) (n+1+t) z) (L:Locked p (a+t+1) t D z g α)
    (T:Tint p (a+t+2) t z g) (X:x<p^(a+t+2)) (C:g x=α):
    Filled p (a+t+1) D (t+1) z x:=by
  induction t generalizing g z x with
  | zero=>
    obtain ⟨o,u,U,rfl⟩:=breakdown X
    exact ((quiet E L T U C).filled ha (E.good.restrict o) H U).up E.good
  | succ t ih=>
    obtain ⟨o,u,U,rfl⟩:=breakdown X
    have V:=L.step E T (i:=o) ⟨u,U,C⟩
    exact (ih (E.down o) V (T.down E.good.lip o) U C).up E.good

end Torus.Pencil.Arbor.Depth.Frond
