import TorusFiveArborFringeTwo
import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth.Fringe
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


theorem price_other (S:Large a K c) (G:Stage a D c (t+1) z f)
    (J:Joined (a+(t+1)+1) D z f)
    (N:¬Shared (a+t+1) D z f i)
    (I:l≠i) (V:h≠i) (M:h≠l)
    (X:3^t<3*mass a t (f ∘ put l)) (Y:3^t<3*mass a t (f ∘ put h)):
    9*mass a t (f ∘ put l)≤5*3^t:=by
  unfold Shared at N
  push Not at N
  obtain ⟨C,_,W⟩:=N
  have P:=G.down M (positive Y)
  have Q:=G.down M.symm (positive X)
  have B:Shared (a+t+1) D z f l:=by
    intro A R
    exact ⟨h,M,(Q.rich Y).includes (W _ V) (fun E=>W _ I (E ▸ R))⟩
  exact two S P (J.down G.good B) (W _ I)

theorem three_cost {x y z u:ℕ} (X:x≤u) (Y:y≤u) (Z:z≤u)
    (P:u<3*x→u<3*y→u<3*z→
      ((9*x≤7*u ∧ 9*y≤7*u ∧ 9*z≤7*u) ∨
       (9*x≤5*u ∧ 9*y≤5*u) ∨ (9*y≤5*u ∧ 9*z≤5*u) ∨ (9*z≤5*u ∧ 9*x≤5*u))):
    9*(x+y+z)≤7*(3*u):=by omega

end Torus.Pencil.Arbor.Depth.Fringe
