import TorusFiveArborFrondNarrow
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

theorem Cheap.color {S:F→Finset ℕ} {g:F→ℕ→F}
    (Q:Cheap S g u) (X:u<3*#(S i)) (Y:u<∑l:F,#(S l)) (I:l≠i)
    (V:0<cell S g i A) (W:0<cell S g l B) (Z:u<3*#(S l)):A=B:=by
  obtain ⟨C,E⟩:=Q.fat X Y
  obtain ⟨D,H⟩:=Q.fat Z Y
  have P:B=C:=by
    by_contra R
    exact W.ne' (Q.hit E I R)
  have U:A=D:=by
    by_contra R
    exact V.ne' (Q.hit H I.symm R)
  have J:D=C:=by
    by_contra R
    have :=Q.hit E I R
    omega
  exact U.trans (J.trans P.symm)

theorem multiple (N:3^m<groupSize 3 (m+1) f A):
    ∃i l:F,l≠i ∧ 0<groupSize 3 m (f ∘ put i) A ∧ 0<groupSize 3 m (f ∘ put l) A:=by
  obtain ⟨i,X⟩:=Density.peak f A m
  have Y:=Density.basic (f ∘ put i) A m
  have V:0<groupSize 3 m (f ∘ put i) A:=by omega
  by_contra! L
  rw [Density.count,sum_eq_single_of_mem i (mem_univ _) ?_] at N
  · omega
  intro l _ I
  exact Nat.eq_zero_of_le_zero (L i l I V)

end Torus.Pencil.Arbor.Depth.Frond
