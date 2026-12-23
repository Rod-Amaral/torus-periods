import TorusFiveArborFrondBoard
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

variable {S:F→Finset ℕ} {g:F→ℕ→F}

theorem Cheap.outside (Q:Cheap S g u) (X:u<6*cell S g i A) (V:B≠A):
    (∑l∈univ.erase i,#(S l))≤price S g i B 1+price S g i B 2:=by
  unfold price
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro l L
  have I:=(mem_erase.mp L).1
  have J:#(S l)=cell S g l A:=by
    rw [←row_add S g l]
    exact sum_eq_single_of_mem A (mem_univ _) (fun x _ K=>Q.hit X I K)
  rw [J]
  rcases (show ∀a b i l:F,b≠a→l≠i→b+1*(l-i)=a ∨ b+2*(l-i)=a by decide)
    A B i l V I with R|R <;>rw [R] <;>omega

theorem Cheap.big (Q:Cheap S g u) (X:u<6*cell S g i A)
    (J:3*#(S i)≤2*u) (Y:u<∑l:F,#(S l)):
    ∀B:F,0<cell S g i B → B=A:=by
  intro B M
  by_contra V
  have L:=Q.outside X V
  have U:=Q _ _ M 1 one_ne_zero
  have W:=Q _ _ M 2 (by decide)
  rw [←sum_erase_add _ _ (mem_univ i)] at Y
  omega

theorem Cheap.fat (Q:Cheap S g u)
    (J:u<3*#(S i)) (Y:u<∑l:F,#(S l)):
    ∃A:F,u<6*cell S g i A:=by
  by_contra! L
  have R:=row_add S g i
  rw [Fringe.triples] at R
  have H:=L 0
  have M:=L 1
  have P:=L 2
  have B:=across S g i 1
  rw [Fringe.triples] at B
  have X:=Q _ 0 (by omega : 0<cell S g i 0) 1 one_ne_zero
  have Z:=Q _ 1 (by omega : 0<cell S g i 1) 1 one_ne_zero
  have V:=Q _ 2 (by omega : 0<cell S g i 2) 1 one_ne_zero
  rw [←sum_erase_add _ _ (mem_univ i)] at Y
  omega

end Torus.Pencil.Arbor.Depth.Frond
