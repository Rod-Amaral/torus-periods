import TorusFiveTrioOne
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def freq (z:ℕ→ℤ) (i c:T) := ∑ t:T,if color z i t=c then (1:ℕ) else 0

theorem hits (hz:Lip 3 z) (flat:¬Active (root 3 z)) (li:l≠i) (si:s≠i) (sl:s≠l) (j r:T) :
    cross 1 1 r z i j.val=freq z l (color z i j+r*(l-i))+
      freq z s (color z i j+r*(s-i)) := by
  rw [cross,three i l s li.symm si.symm sl.symm,sum_insert (by simp [li.symm,si.symm]),
    sum_insert (by simp [sl.symm]),sum_singleton]
  have g (l:T) (ne:l≠i):
      (∑ y∈range (3^1),if l≠i ∧ matchAt 3 1 0 r ((put l y:ℤ)-put i j.val)
        (z (put l y)-z (put i j.val)) then 1 else 0)=
        freq z l (color z i j+r*(l-i)) := by
    rw [sum_digits 3 0,freq]
    apply sum_congr rfl
    intro t _
    simp only [pow_zero,sum_range_one,put_zero,ne,ne_eq,not_false_eq_true,true_and,
      second_match hz flat,color]
    have w (a b:T) : a-r*l=b-r*i ↔ a=b+r*(l-i) := by
      constructor <;> intro e <;> linear_combination e
    simp only [w]
    rfl
  rw [g l li,g s si];simp

theorem at_least (t u:T) (ut:u≠t) (e:color z i u=color z i t) :
    2≤freq z i (color z i t) := by
  rw [freq,←card_filter]
  exact one_lt_card.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,e⟩,t,mem_filter.mpr ⟨mem_univ _,rfl⟩,ut⟩

theorem at_one (t u m:T) (ut:u≠t) (e:color z i u=color z i t)
    (diff:color z i m≠color z i t) : freq z i (color z i m)=1 := by
  have mt:m≠t:=fun a=>diff (a ▸ rfl)
  have ne:color z i m≠color z i u:=by rw [e];exact diff
  have mu:m≠u:=fun a=>ne (a ▸ rfl)
  rw [freq,three t u m ut.symm mt.symm mu.symm]
  rw [sum_insert (by simp [ut.symm,mt.symm]),sum_insert (by simp [mu.symm]),sum_singleton]
  simp [diff.symm,ne.symm]

#print axioms hits

end Torus.Pencil.Trio
