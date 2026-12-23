import TorusFiveArborFrondRetain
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

theorem different (I:B≠A) (f:ℕ→F) (m:ℕ):
    groupSize 3 m f A+groupSize 3 m f B≤3^m:=by
  unfold groupSize
  rw [←card_union_of_disjoint (by
    refine disjoint_left.mpr ?_
    intro u M L
    exact I ((mem_filter.mp L).2.symm.trans (mem_filter.mp M).2))]
  exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (card_range _).le

theorem rare (G:Trial a D c t z f) (W:2*(a+2)+c≤heightIndex 3 (a+2))
    (N:Alone (a+t+1) D z f B) (M:Moves 3 (a+t+2) f):
    6*groupSize 3 (a+t+2) f B≤3^(a+t+2):=by
  obtain ⟨A,U⟩:=main G W N
  have I:B≠A:=by
    rintro rfl
    obtain ⟨x,X,y,Y,L⟩:=M
    exact L ((U.frozen x X).trans (U.frozen y Y).symm)
  have :=different I f (a+t+2)
  have V:5*3^(a+t+2)≤6*groupSize 3 (a+t+2) f A:=U.1
  omega

theorem varying (F₀:6*groupSize 3 (m+1) f B≤3^(m+1))
    (V:Present 3 m (f ∘ put i) B):Moves 3 m (f ∘ put i):=by
  by_contra L
  obtain ⟨x,X,C⟩:=V
  have S:=still L
  have E:Solid 3 m (f ∘ put i) B:=fun y Y=>(S y Y).trans ((S x X).symm.trans C)
  have Z:=solid_card E
  rw [Density.count,pow_succ'] at F₀
  have K:=single_le_sum (s:=univ) (f:=fun i=>groupSize 3 m (f ∘ put i) B)
    (fun _ _=>Nat.zero_le _) (mem_univ i)
  have P:0<3^m:=by positivity
  omega

end Torus.Pencil.Arbor.Depth.Frond
