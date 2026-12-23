import TorusFiveArborFrondHalf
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

def Alone (m D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (B:F):Prop:=
  ∀C:F,Appears m D z f C → C=B

def Except (m D t:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A B:F):Prop:=
  ∀x<3^(m+1),f x≠A → f x=B ∧ Filled 3 m D (t+1) z x

def Typical (m D t:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A B:F):Prop:=
  5*3^(m+1)≤6*groupSize 3 (m+1) f A ∧ Except m D t z f A B

theorem banal (S:Solid 3 (m+1) f A):Typical m D t z f A B:=
  ⟨heavy S,fun _ X N=>False.elim (N (S _ X))⟩

theorem still (N:¬Moves 3 m f):Solid 3 m f (f 0):=by
  intro u U
  by_contra C
  exact N ⟨u,U,0,by positivity,C⟩

theorem two_sum (M:∀x<3^m,f x≠A→f x=B):
    3^m≤groupSize 3 m f A+groupSize 3 m f B:=by
  unfold groupSize
  have K:range (3^m)⊆(range (3^m)).filter (fun x=>f x=A) ∪
      (range (3^m)).filter (fun x=>f x=B):=by
    intro x X
    by_cases V:f x=A
    · exact mem_union_left _ (mem_filter.mpr ⟨X,V⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨X,M _ (mem_range.mp X) V⟩)
  simpa only [card_range] using (card_le_card K).trans (card_union_le _ _)

end Torus.Pencil.Arbor.Depth.Frond
