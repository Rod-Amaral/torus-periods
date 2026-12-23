import TorusFiveArborFrondShape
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
local notation "Trial" => Torus.Pencil.Arbor.Depth.Fringe.Stage

theorem gather (H:Feasible 3 (m+2) n z)
    (Q:∀i:F,Typical m D t (child z i) (f ∘ put i) A B):
    Typical (m+1) D (t+1) z f A B:=by
  constructor
  · rw [Density.count,Fringe.triples,pow_succ']
    have :=(Q 0).1
    have :=(Q 1).1
    have :=(Q 2).1
    omega
  intro x X N
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  obtain ⟨E,V⟩:=(Q i).2 u U N
  exact ⟨E,V.up H⟩

theorem common (G:Trial a D c (t+1) z f) (W:2*(a+2)+c≤heightIndex 3 (a+2))
    (Q:∀i:F,∃A:F,Typical (a+t+1) D t (child z i) (f ∘ put i) A B):
    ∃A:F,Typical (a+t+2) D (t+1) z f A B:=by
  obtain ⟨A,U⟩:=Q 0
  refine ⟨A,gather G.good ?_⟩
  intro i
  obtain ⟨C,V⟩:=Q i
  have E:=compare G W U.1 V.1
  rwa [E]

end Torus.Pencil.Arbor.Depth.Frond
