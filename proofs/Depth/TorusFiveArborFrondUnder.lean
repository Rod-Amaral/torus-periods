import TorusFiveArborFrondFull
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

theorem dry (G:Fringe.Stage a D c t z f) (W:2*(a+2)+c≤heightIndex 3 (a+2)):
    Barren 3 D t (a+t+1) (2*(a+1)+c+D+1+t) z:=by
  apply no_pocket (by decide) G.good (by omega)
  rw [show a+t+1-t+1=a+2 by omega]
  omega

theorem descend (G:Fringe.Stage a D c (t+1) z f)
    (I:l≠i) (X:Moves 3 (a+t+2) (f ∘ put l)):Fringe.Stage a D c t (child z i) (f ∘ put i):=by
  refine ⟨G.good.restrict i,G.tint.down G.good.lip i,?_,by have:=G.small;omega,G.start,G.bound⟩
  intro A
  apply (G.room A).step G.good G.tint
  by_contra L
  unfold Beyond at L
  push Not at L
  obtain ⟨x,U,y,V,C⟩:=X
  exact C ((L _ I x U).trans (L _ I y V).symm)

theorem private_full (G:Fringe.Stage a D c (t+1) z f) (W:2*(a+2)+c≤heightIndex 3 (a+2))
    (M:∀l:F,l≠i → ∀y<3^(a+t+2),f (put l y)≠C)
    (X:x<3^(a+t+2)) (E:f (put i x)=C):
    Filled 3 (a+t+2) D (t+2) z (put i x):=by
  have K:=(G.room C).lock G.good G.tint G.small M
  have R:=G.bound
  exact (complete G.start (by omega) ((dry G W).down i) K
    (G.tint.down G.good.lip i) X E).up G.good

end Torus.Pencil.Arbor.Depth.Frond
