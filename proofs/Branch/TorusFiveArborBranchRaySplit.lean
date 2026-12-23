import TorusFiveArborBranchRayFanCost
namespace Torus.Pencil.Arbor.Depth.BranchRay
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

theorem decompose (T:Tint 3 (m+1) t z f) (X:x<3^m) (C:f (put i x)=A) (b:ℕ):
    groupSize 3 (m+1) f A≤groupSize 3 m (f ∘ put i) A+
      ((fan m (t+1) 1 z i x).card+(fan m (t+1) 2 z i x).card+
        laterSum b m (t+2) z i x):=by
  have E:laterSum b m (t+2) z i x=∑l:F,∑w∈range (3^m),future b z i l x w (t+2):=by
    unfold laterSum future cross
    rw [sum_comm]
    exact sum_congr rfl fun _ _=>sum_comm
  rw [sizes,←add_sum_erase _ _ (mem_univ i),add_le_add_iff_left,E]
  unfold fan
  rw [card_filter,card_filter,sum_digits,sum_digits,←sum_add_distrib,←sum_add_distrib]
  apply le_trans _ (sum_le_sum_of_subset (erase_subset i (univ:Finset (ZMod 3))))
  apply sum_le_sum
  intro l W
  unfold groupSize
  rw [card_filter,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro y Y
  have L:=(mem_erase.mp W).1
  split
  next J=>
    by_cases M:Related (t+1) z (put i x) (put l y)
    · apply le_trans _ (Nat.le_add_left _ _)
      exact future_pos L (Int.modEq_iff_dvd.mpr M)
    obtain ⟨r,R,V⟩:=Halves.slope (agree_digit T A) L X (mem_range.mp Y) C J M
    apply le_trans _ (Nat.le_add_right _ _)
    rw [put_cast]
    rcases (show ∀r:F, r ≠ 0 → r = 1 ∨ r = 2 by decide) r R with rfl|rfl
    · exact le_trans (by rw [ite_eq_left (And.intro L V)]) (Nat.le_add_right _ _)
    exact le_trans (by rw [ite_eq_left (And.intro L V)]) (Nat.le_add_left _ _)
  exact Nat.zero_le _

theorem row_sum (m:ℕ) (f:ℕ→F) (A:F) (K:0≠r):
    groupSize 3 (m+1) f A=groupSize 3 m (f ∘ put i) A+
      (groupSize 3 m (f ∘ put (i+r)) A+groupSize 3 m (f ∘ put (i-r)) A):=by
  rw [sizes]
  have E:∀g:F→ℕ,∀i r:F,0≠r→∑j:F,g j=g i+(g (i+r)+g (i-r)):=by
    intro g i r R
    rw [sum3]
    have eq:∀i r:F,0≠r→(i=0∧i+r=1∧i-r=2) ∨ (i=0∧i+r=2∧i-r=1) ∨
      (i=1∧i+r=0∧i-r=2) ∨ (i=1∧i+r=2∧i-r=0) ∨
      (i=2∧i+r=0∧i-r=1) ∨ (i=2∧i+r=1∧i-r=0):=by decide
    rcases eq _ _ R with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩ <;>
      rw [v,w,u] <;> omega
  exact E _ i r K
end Torus.Pencil.Arbor.Depth.BranchRay
