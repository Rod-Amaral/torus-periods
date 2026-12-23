import TorusFiveTrioChoose
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem neighbors (i:T) (g:T→ℕ) : ∑l:T,g l=g i+g (i+1)+g (i-1) := by
  have a:i≠i+1:=by simp
  have b:i≠i-1:=by simp [sub_eq_add_neg]
  have c:i+1≠i-1:=by rw [sub_eq_add_neg,ne_eq,add_right_inj];decide
  rw [three _ _ _ a b c]
  simp [a,b,c,add_assoc]

theorem Label.count (H:Label z) (i:T) (v:T) :
    (∑j:T,if color z i j=v then (1:ℕ) else 0)=weight (frequent H i) (single H i) v := by
  rw [H.sum i,H.same]
  unfold weight frequent single
  have:=H.rare i
  split_ifs <;> first | decide | grind

theorem Label.cross (H:Label z) (hz:Lip 3 z) (flat:¬Active (root 3 z)) (r i j:T) :
    cross 1 1 r z i j.val=ray (frequent H) (single H) i (color z i j) r := by
  rw [Tree.cross,neighbors i]
  have g (l:T) (ne:l≠i):
      (∑ y∈range (3^1),if l≠i ∧ matchAt 3 1 0 r ((put l y:ℤ)-put i j.val)
        (z (put l y)-z (put i j.val)) then 1 else 0)=
        weight (frequent H l) (single H l) (color z i j+r*(l-i)) := by
    rw [sum_digits 3 0,←H.count]
    apply sum_congr rfl
    intro t _
    simp only [pow_zero,sum_range_one,put_zero,ne,ne_eq,not_false_eq_true,true_and,
      second_match hz flat,color]
    have w (a b:T) : a-r*l=b-r*i ↔ a=b+r*(l-i) := by
      constructor <;> intro e <;> linear_combination e
    simp only [w]
    rfl
  rw [g (i+1) (by simp),g (i-1) (by simp),ray]
  simp [sub_eq_add_neg]

#print axioms Label.cross

end Torus.Pencil.Trio
