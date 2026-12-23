import TorusFiveArborTrineCarry
namespace Torus.Pencil.Arbor.Depth.Trine
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
variable {C I J K L:ZMod 3}

theorem late_charge (L:Lip 3 z) (P:PartialPrefix 3 (m+1) D z f B)
    (X:x<3^m) (U:f (put i x)=B) (b:ℕ):
    groupSize 3 (m+1) f B+3*Duet.late m b D (child z i) x≤
      groupSize 3 m (f ∘ put i) B+Duet.late (m+1) b D z (put i x):=by
  have E:laterSum b m D z i x=∑l:F,∑w∈range (3^m),future b z i l x w D:=by
    unfold laterSum future cross
    rw [sum_comm]
    exact sum_congr rfl fun _ _=>sum_comm
  rw [late_step L,←add_assoc,add_le_add_iff_right,sizes,←add_sum_erase _ _ (mem_univ i),E]
  apply Nat.add_le_add_left
  apply le_trans _ (sum_le_sum_of_subset (erase_subset i (univ:Finset (ZMod 3))))
  apply sum_le_sum
  intro l W
  unfold groupSize
  rw [card_filter]
  apply sum_le_sum
  intro y Y
  split
  next C=>
    exact future_pos (mem_erase.mp W).1
      (Int.modEq_iff_dvd.mpr (P _ (put_lt i X) U _ (put_lt l (mem_range.mp Y)) C))
  exact Nat.zero_le _

def Dense (m:ℕ) (f:ℕ→F) (B:F):Prop:=3^m≤6*groupSize 3 m f B

theorem Dense.next (U:Dense (m+1) f B):∃i:F,Dense m (f ∘ put i) B:=by
  by_contra! R
  unfold Dense at R U
  push Not at R
  have W:=sum_lt_sum_of_nonempty (s:=univ) (f:=fun i:F=>6*groupSize 3 m (f ∘ put i) B)
    (g:=fun _:F=>3^m) univ_nonempty (fun i _=>R i)
  rw [←mul_sum,←sizes,sum_const,card_univ,ZMod.card,smul_eq_mul,←pow_succ'] at W
  exact W.not_ge U

def Bill (a t D b j:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (B:F):Prop:=
  ∃x<3^(a+t+2), f x=B ∧ (12*(a+1)+2*j)*3^(a+t+1)+6*groupSize 3 (a+t+2) f B≤
      6*Duet.late (a+t+2) b D z x+6*3^(a+t+2)

theorem initial_bill (L:Lip 3 z) (V:Witness (a+t+2) t D z f B):Bill a t D b 0 z f B:=by
  obtain ⟨x,X,U,K⟩:=witness_load L V b
  refine ⟨x,X,U,?_⟩
  rw [show 12*(a+1)+2*0=6*(2*(a+1)) by omega,mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left 6 K) (Nat.mul_le_mul_left 6 group_le)
end Torus.Pencil.Arbor.Depth.Trine
