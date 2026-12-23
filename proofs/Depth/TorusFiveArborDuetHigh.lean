import TorusFiveArborDuetLate
namespace Torus.Pencil.Arbor.Depth.Duet
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth

theorem late_all (L:Lip 3 z) (X:x<3^m) (V:DeepAt 3 0 m D z x) (b:ℕ):
    2*m*3^m ≤ 3*late m b D z x:=by
  induction m generalizing z x with
  | zero=>simp
  | succ m ih=>
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    have V':DeepAt 3 1 (m+1) D z (put i u):=by
      intro w W _ y Y j _ G
      exact V _ W (by simp [Nat.ModEq, Nat.mod_one]) _ Y _ (by omega) G
    have K:=ih (L.sub i) U ((at_child (a:=0) L i).mp V')
    have M:2*3^m≤laterSum b m D z i u:=by
      unfold laterSum cross
      rw [sum_comm]
      apply le_trans _ (sum_le_sum_of_subset (erase_subset i (univ:Finset (ZMod 3))))
      have A:2*3^m=∑_∈univ.erase i,3^m:=by simp [card_erase_of_mem,ZMod.card]
      rw [A]
      apply sum_le_sum
      intro l H
      rw [sum_comm]
      have B:3^m=∑_∈range (3^m),1:=by simp
      apply B.le.trans
      apply sum_le_sum
      intro y W
      have Y:=mem_range.mp W
      have P:=V _ (put_lt i U) (Nat.ModEq.refl _) _ (put_lt l Y) 0 (by decide) (by simp)
      rw [zero_add] at P
      exact future_pos (b:=b) (mem_erase.mp H).1 (Int.modEq_iff_dvd.mpr P)
    rw [late_step L,pow_succ',show 2*(m+1)*(3*3^m)=3*(2*m*3^m)+6*3^m by ring]
    omega

theorem late_high (L:Lip 3 z) (X:x<3^(a+t+1))
    (V:DeepAt 3 t (a+t+1) D z x) (b:ℕ):
    2*(a+1)*3^(a+t)≤late (a+t+1) b D z x:=by
  induction t generalizing z x with
  | zero=>
    have K:=late_all L X V b
    rw [pow_succ',←mul_assoc,mul_right_comm] at K
    exact Nat.le_of_mul_le_mul_left (by convert K using 1;ring) (by decide:0<3)
  | succ t ih=>
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    have K:=ih (L.sub i) U ((at_child L i).mp V)
    apply le_trans _ (late_ge L i _ _ _ _)
    rw [←add_assoc a t 1,pow_succ' 3 (a+t),mul_left_comm]
    exact Nat.mul_le_mul_left 3 K

theorem witness_load (L:Lip 3 z) (V:Witness (a+t+2) t D z f A) (b:ℕ):
    ∃x<3^(a+t+2),f x=A ∧ 2*(a+1)*3^(a+t+1)≤late (a+t+2) b D z x:=by
  obtain ⟨x,X,C,V⟩:=V
  exact ⟨x,X,C,late_high (a:=a) (t:=t+1) L X V b⟩

end Torus.Pencil.Arbor.Depth.Duet
