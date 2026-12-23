import TorusFiveArborFrondRule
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

def cell (S:F→Finset ℕ) (g:F→ℕ→F) (i A:F):ℕ:=
  #((S i).filter (fun x=>g i x=A))

def price (S:F→Finset ℕ) (g:F→ℕ→F) (i A r:F):ℕ:=
  ∑l∈univ.erase i,cell S g l (A+r*(l-i))

def Cheap (S:F→Finset ℕ) (g:F→ℕ→F) (u:ℕ):Prop:=
  ∀i A:F,0<cell S g i A → ∀r:F,r≠0 → 6*price S g i A r≤u

theorem row_add (S:F→Finset ℕ) (g:F→ℕ→F) (i:F):∑A:F,cell S g i A=#(S i):=by
  simp only [cell,card_filter]
  rw [sum_comm]
  simp

theorem across (S:F→Finset ℕ) (g:F→ℕ→F) (i r:F):
    ∑A:F,price S g i A r=∑l∈univ.erase i,#(S l):=by
  unfold price
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [←row_add S g l]
  exact Equiv.sum_comp (Equiv.addRight (r*(l-i))) (cell S g l)

theorem Cheap.hit {S:F→Finset ℕ} {g:F→ℕ→F}
    (Q:Cheap S g u) (X:u<6*cell S g i A) (I:l≠i) (V:B≠A):cell S g l B=0:=by
  by_contra! L
  let r:F:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr V.symm) (sub_ne_zero.mpr I.symm)
  have B₀:=Q _ _ (Nat.pos_of_ne_zero L) r R
  unfold price at B₀
  have E:B+r*(i-l)=A:=by
    unfold r
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)]
    abel
  have K:=single_le_sum (s:=univ.erase l) (f:=fun h=>cell S g h (B+r*(h-l)))
    (fun _ _=>Nat.zero_le _) (mem_erase.mpr ⟨I.symm,mem_univ i⟩)
  rw [E] at K
  omega

end Torus.Pencil.Arbor.Depth.Frond
