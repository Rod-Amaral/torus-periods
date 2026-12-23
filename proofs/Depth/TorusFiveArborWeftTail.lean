import TorusFiveArborWeftFullCost
namespace Torus.Pencil.Stagger
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b g x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {r:ZMod 3}

theorem halves (k b:ℕ):(∑g∈range k,b/2^(g+1))≤b:=by
  induction k generalizing b with
  | zero=>simp
  | succ k ih=>
    rw [sum_range_succ']
    simp only [pow_succ' 2 (_+1),←Nat.div_div_eq_div_mul]
    have :=ih (b/2)
    omega

theorem quota_bound (k:ℕ):allowed_width k≤3^k+2*k+1:=by
  unfold allowed_width quota
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  have V:=halves (2*(k+1)) (3^k-1)
  have :=Nat.pow_pos (by decide:0<3) (n:=k)
  omega

theorem full_step (a:ℕ):full_cost (a+1)=2*allowed_width (a+1)+3*full_cost a:=by
  unfold full_cost
  rw [sum_range_succ',add_comm,mul_sum]
  simp only [Nat.sub_zero,pow_zero,mul_one,Nat.succ_sub_succ_eq_sub]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ']
  ring

theorem tail (a:ℕ) (H:3≤a):
    full_cost a+(2*a+4)≤(2*(a+1)+5)*3^a:=by
  induction a,H using Nat.le_induction with
  | base=>decide
  | succ a _ ih=>
    rw [full_step]
    have V:=quota_bound (a+1)
    rw [show (2*(a+1+1)+5)*3^(a+1)=3*((2*(a+1)+5)*3^a)+2*3^(a+1) by ring]
    omega

theorem strict_budget (a:ℕ):full_cost a<(2*(a+1)+5)*3^a:=by
  by_cases L:3≤a
  · have :=tail a L;omega
  interval_cases a <;> decide
end Torus.Pencil.Stagger
