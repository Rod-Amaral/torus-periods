import TorusFiveTrioThird
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def cell (z:ℕ→ℤ) (i c x:T) :=
  ∑ j:T,if color z i j=c ∧ next z i j=x then (1:ℕ) else 0

theorem third (hz:Lip 3 z) (flat:¬Active (root 3 z)) (r i j:T) :
    cross 1 2 r z i j.val=cell z (i+1) (color z i j) (next z i j+r)+
      cell z (i-1) (color z i j) (next z i j-r) := by
  rw [Tree.cross,neighbors i]
  have g (l:T) (ne:l≠i):
      (∑ y∈range (3^1),if l≠i ∧ matchAt 3 2 0 r ((put l y:ℤ)-put i j.val)
        (z (put l y)-z (put i j.val)) then 1 else 0)=
        cell z l (color z i j) (next z i j+r*(l-i)) := by
    rw [sum_digits 3 0,cell]
    apply sum_congr rfl
    intro t _
    simp only [pow_zero,sum_range_one,put_zero,ne,ne_eq,not_false_eq_true,true_and,
      third_match hz flat]
  rw [g (i+1) (by simp),g (i-1) (by simp)]
  simp [sub_eq_add_neg]

theorem Label.cell_pair (H:Label z) (i t:T) :
    cell z i (frequent H i) t=oneIf (next z i (H.A i)) t+oneIf (next z i (H.B i)) t := by
  rw [cell,H.sum i]
  simp [oneIf,H.same,frequent,(H.rare i).symm]

theorem Label.cell_single (H:Label z) (i t:T) :
    cell z i (single H i) t=oneIf (next z i (H.C i)) t := by
  rw [cell,H.sum i]
  simp [oneIf,H.same,single,H.rare i]

#print axioms third

end Torus.Pencil.Trio
