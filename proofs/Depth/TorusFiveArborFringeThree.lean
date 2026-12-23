import TorusFiveArborFringeTier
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


theorem three (S:Large a K c) (G:Stage a D c t z f)
    (J:Joined (a+t+1) D z f):9*mass a t f≤7*3^t:=by
  induction t generalizing z f with
  | zero=>rw [G.terminal S J];decide
  | succ t ih=>
    rw [mass,triples,pow_succ']
    apply three_cost (low _ _ _) (low _ _ _) (low _ _ _)
    intro X Y Z
    by_cases M:Shared (a+t+1) D z f 2
    · by_cases N:Shared (a+t+1) D z f 0
      · by_cases P:Shared (a+t+1) D z f 1
        · exact .inl ⟨ih (G.down (by decide:(1:F)≠0) (positive Y)) (J.down G.good N),
            ih (G.down (by decide:(2:F)≠1) (positive Z)) (J.down G.good P),
            ih (G.down (by decide:(0:F)≠2) (positive X)) (J.down G.good M)⟩
        exact .inr (.inr (.inr
          ⟨price_other S G J P (by decide) (by decide) (by decide) Z X,
           price_other S G J P (by decide) (by decide) (by decide) X Z⟩))
      exact .inr (.inr (.inl
        ⟨price_other S G J N (by decide) (by decide) (by decide) Y Z,
         price_other S G J N (by decide) (by decide) (by decide) Z Y⟩))
    exact .inr (.inl
      ⟨price_other S G J M (by decide) (by decide) (by decide) X Y,
       price_other S G J M (by decide) (by decide) (by decide) Y X⟩)

end Torus.Pencil.Arbor.Depth.Fringe
