import TorusFiveArborFrondAlign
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

theorem shown (P:0<groupSize 3 m f A):Present 3 m f A:=by
  obtain ⟨x,Y⟩:=card_pos.mp P
  obtain ⟨U,C⟩:=mem_filter.mp Y
  exact ⟨x,mem_range.mp U,C⟩

theorem two_thirds (E:Barren 3 D t (a+t+1) (n+t) z) (L:Locked 3 (a+t+1) t D z f A)
    (T:Tint 3 (a+t+2) t z f):
    groupSize 3 (a+t+2) f A≤2*3^(a+t+1):=by
  induction t generalizing z f with
  | zero=>
    by_contra! R
    apply varies E L
    intro x X
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    have V:0<groupSize 3 (a+1) (f ∘ put i) A:=by
      have S:=Density.single (p:=3) (fun l=>groupSize 3 (a+1) (f ∘ put l) A)
        (fun l=>Density.basic (f ∘ put l) A (a+1)) i
      rw [Nat.add_zero,Density.count] at R
      omega
    obtain ⟨y,Y,C⟩:=shown V
    exact fixed_child E.good T Y C u U
  | succ t ih=>
    obtain ⟨i,V⟩:=Density.peak f A (a+t+2)
    by_contra! R
    rw [show a+(t+1)+2=a+t+2+1 by omega,show a+(t+1)+1=a+t+1+1 by omega,pow_succ'] at R
    have P:=shown (by omega:0<groupSize 3 (a+t+2) (f ∘ put i) A)
    have K:=ih (E.down i) (L.step E T P) (T.down E.good.lip i)
    omega

end Torus.Pencil.Arbor.Depth.Frond
