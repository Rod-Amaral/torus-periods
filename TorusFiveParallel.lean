import TorusFiveNoFull

/-! Four points of an arc cannot determine only three directions
    over a field of odd characteristic. -/
namespace Torus.Five.Profile
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → K} {a b c d : K}

theorem parallelogram (ab : a ≠ b) (cd : c ≠ d) (ac : a ≠ c) (bd : b ≠ d)
    (p : sec f a b=sec f c d) (q : sec f a c=sec f b d)
    (ne : sec f a b ≠ sec f a c) :
    a+d=b+c := by
  let s := sec f a b
  let t := sec f a c
  have x : s*(b-a)=f b-f a := div_mul_cancel₀ _ (sub_ne_zero.mpr ab.symm)
  have y : s*(d-c)=f d-f c := by unfold s;rw [p,sec,div_mul_cancel₀ _ (sub_ne_zero.mpr cd.symm)]
  have z : t*(c-a)=f c-f a := div_mul_cancel₀ _ (sub_ne_zero.mpr ac.symm)
  have w : t*(d-b)=f d-f b := by unfold t;rw [q,sec,div_mul_cancel₀ _ (sub_ne_zero.mpr bd.symm)]
  have e : (s-t)*(a+d-(b+c))=0 := by linear_combination y-x-w+z
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne))

theorem four_arcs (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (p : sec f a b=sec f c d) (q : sec f a c=sec f b d) (r : sec f a d=sec f b c)
    (ne : sec f a b ≠ sec f a c) (ne' : sec f a b ≠ sec f a d) : False := by
  have e := parallelogram ab cd ac bd p q ne
  have h := parallelogram ab cd.symm ad bc (p.trans (sec_equal _ _ _)) r ne'
  have eq : (2:K)*(d-c) = 0 := by linear_combination e-h
  exact cd (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by decide))).symm

#print axioms four_arcs
end Torus.Five.Profile
