import TorusFiveArborWeftSize
namespace Torus.Pencil.Stagger
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b g x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {r:ZMod 3}

def ceiling (a d:ℕ) (r:F):ℕ:=∑j∈range (a+1),grant a j d r*3^j

theorem upper (X:x<3^(a+1)) (W:r≠0 ∨ (a+1)*(2*(a+1))≤d+1):
    load (a+1) d r (code a) x+gap (a+1) d r (code a) x≤ceiling a d r:=by
  have K (x:ℕ) (L:x<3^(a+1)):load (a+1) d r (code a) x≤ceiling a d r:=by
    rw [load_charge,ceiling]
    apply sum_le_sum
    intro j J
    exact Nat.mul_le_mul_right _ (cell_max L (mem_range.mp J) W)
  apply le_trans _ (Nat.add_sub_of_le (K x X)).le
  apply Nat.add_le_add_left
  apply gap_le
  intro y Y _
  rw [Nat.add_sub_of_le (K x X)]
  exact K y Y

theorem one_use (a j b g:ℕ):
    (∑d∈range (b+1),if d+j=a+(a+1)*g then quota (a-j) g else 0)≤quota (a-j) g:=by
  apply le_trans (b:=∑d∈range (b+1),if d=a+(a+1)*g-j then quota (a-j) g else 0)
  · apply sum_le_sum
    intro d _
    split
    next H=>rw [ite_eq_left (show d=a+(a+1)*g-j by omega)]
    exact Nat.zero_le _
  rw [sum_ite_eq']
  split <;> omega

theorem per_rank (a j b:ℕ) (R:r≠0):
    (∑d∈range (b+1),grant a j d r)≤allowed_width (a-j):=by
  unfold grant
  simp only [ite_eq_right R]
  rw [sum_comm]
  exact sum_le_sum (fun g _=>one_use a j b g)

theorem spent (a j b:ℕ):
    (∑w∈Allowed 3 (b+1),grant a j w.1 w.2)≤2*allowed_width (a-j):=by
  have E:Allowed 3 (b+1)=insert (b,(0:F)) (range (b+1) ×ˢ units 3):=by
    ext ⟨d,r⟩
    rw [allowed_iff,mem_insert,mem_product,mem_range,mem_units,Prod.mk.injEq]
    by_cases h:r=0 <;> simp [h]
    omega
  rw [E,sum_insert (by simp),sum_product,show grant a j b 0=0 by simp [grant],zero_add,sum_comm]
  have P:=sum_le_sum (s:=units 3) (fun u U=>per_rank a j b (mem_units.mp U))
  rwa [sum_const,units_card,smul_eq_mul] at P

def full_cost (a:ℕ):ℕ:=∑j∈range (a+1),2*allowed_width (a-j)*3^j

theorem cover_sum (a b:ℕ):
    (∑w∈Allowed 3 (b+1),ceiling a w.1 w.2)≤full_cost a:=by
  unfold ceiling full_cost
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [←sum_mul]
  exact Nat.mul_le_mul_right _ (spent a j b)
end Torus.Pencil.Stagger
