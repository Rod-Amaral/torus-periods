import TorusFiveArborBranchRayTipMates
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

def HeavyFacts (z:ℕ→ℤ) (f:ℕ→F):Prop :=
  ∀A B:F,World 3 2 14 3 z f A B→378≤groupSize 3 6 f A→
    ∀i l h:F,∀x<27,f (vertex i l h x)=A→135≤row 4 f A i→54≤weight 4 f A i l→
      Gain 5 3 (child z i) (f ∘ put i) A→Solid 3 3 (tipf f i l h) A→
      TipLight z i l h x ∧ ∀y<27,(3:ℤ)^4∣tipz z i l h y-tipz z i l h x

def SafeFacts (z:ℕ→ℤ) (f:ℕ→F):Prop :=
  ∀A B:F,World 3 2 14 3 z f A B→∀i l h:F,∀x<27,
    Gain 3 3 (tipz z i l h) (tipf f i l h) A→Solid 3 3 (tipf f i l h) A→
    Avoid z i l h x

theorem reject (G:World 3 2 14 3 z f A B) (M:378≤groupSize 3 6 f A)
    (L:HeavyFacts z f) (R:SafeFacts z f):False:=by
  refine Case.reject (A:=A) (B:=B) (z:=z) (f:=f) ⟨G,M,?_,?_⟩
  · intro i l h x X C Q J₁
    exact L A B G M i l h x X C Q J₁ (row_gain G (by omega)) (tip_solid G X C)
  intro i l h x X C Q
  exact R A B G i l h x X (((row_gain G Q).down l).down h) (tip_solid G X C)

theorem third729_aux (H:Feasible 3 6 14 z) (T:Tint 3 6 2 z f)
    (V:Binary 6 f A B) (N:A≠B) (L:HeavyFacts z f) (R:SafeFacts z f):
    ConstantClass 6 2 f:=by
  by_contra Q
  have G:=world (k:=3) (t:=2) H T V N (full_split (k:=3) (t:=2) H.lip T V N Q)
  have D₁:=V.total N
  obtain ⟨u,U⟩:=(Canopy.blocks (k:=3) (t:=2) H.lip T A).multiple
  obtain ⟨v,W⟩:=(Canopy.blocks (k:=3) (t:=2) H.lip T B).multiple
  by_cases K:378≤groupSize 3 6 f A
  · exact reject G K L R
  norm_num at U W D₁
  exact reject G.swap (by omega) L R
end Torus.Pencil.Arbor.Depth.BranchRay.Tips
