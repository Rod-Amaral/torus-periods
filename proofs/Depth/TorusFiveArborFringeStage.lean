import TorusFiveArborFringeMass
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

structure Stage (a D c t:ℕ) (z:ℕ→ℤ) (f:ℕ→F):Prop where
  good:Feasible 3 (a+t+2) (2*(a+1)+c+D+1+t) z
  tint:Tint 3 (a+t+2) t z f
  room:∀A:F,OpenLevels 3 (a+t+1) t D z f A
  small:t<D
  start:0<a
  bound:2*(a+1)+c≤heightIndex 3 (a+1)

def Witness (m D:ℕ) (z:ℕ→ℤ) (x:ℕ):Prop:=∃k:ℕ,Filled 3 m D k z x

def Appears (m D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∃x<3^(m+1),f x=A ∧ Witness m D z x

def Joined (m D:ℕ) (z:ℕ→ℤ) (f:ℕ→F):Prop:=
  ∀x<3^(m+1),Witness m D z x→∀y<3^(m+1),Witness m D z y→f x=f y→(3:ℤ)^D∣z y-z x

theorem Stage.down (G:Stage a D c (t+1) z f)
    (I:l≠i) (X:0<mass a t (f ∘ put l)):Stage a D c t (child z i) (f ∘ put i):=by
  refine ⟨G.good.restrict i,G.tint.down G.good.lip i,?_,by have:=G.small;omega,G.start,G.bound⟩
  intro A
  apply (G.room A).step G.good G.tint
  by_contra L
  unfold Beyond at L
  push Not at L
  exact X.ne' (absent (A:=A) fun y Y=>L _ I y Y)

theorem Witness.up (H:Feasible 3 (m+2) n z) (W:Witness m D (child z i) x):
    Witness (m+1) D z (put i x):=by
  obtain ⟨k,K⟩:=W
  exact ⟨k+1,K.up H⟩

theorem Appears.up (H:Feasible 3 (m+2) n z) (W:Appears m D (child z i) (f ∘ put i) A):
    Appears (m+1) D z f A:=by
  obtain ⟨x,X,C,Y⟩:=W
  exact ⟨_,put_lt i X,C,Y.up H⟩

end Torus.Pencil.Arbor.Depth.Fringe
