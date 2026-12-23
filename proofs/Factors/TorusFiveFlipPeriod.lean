import TorusFiveFlipUpper

namespace Torus.BinaryThree
open Pencil
variable {a L:ℕ}

theorem period_early (per:SetPeriod (2^(a+4)*3) L)
    (short:¬2^(2*(a+4))*27 ∣ L) :
    ∃ z, Feasible 2 (a+4) (2*(a+4)-1) z ∧ ∃ t, 0<t ∧ t≤a+1 ∧ (3≤a → t≤a) ∧
      Prefix 2 (a+4) t z ∧ ¬Prefix 2 (a+4) (t+1) z ∧
      SingleDigit (a+4) t z ∧ SmallerGraph (a+4) t z := by
  obtain ⟨z,h,t,ht,le,b,c,d,e⟩ := period_single per short
  have early : t≤a+1 := by
    by_contra! no
    apply h.last_flip (by omega)
    rw [show t=a+2 by omega] at b
    exact b
  refine ⟨z,h,t,ht,early,?_,b,c,d,e⟩
  intro hi
  by_contra! no
  apply h.penultimate hi
  rw [show t=a+1 by omega] at b
  exact b

#print axioms period_early
end Torus.BinaryThree
