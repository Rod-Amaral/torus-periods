import TorusFiveGlobalMark
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

variable {i v f:Tag q a p}

abbrev toy (i:Tag q a p) : Dummy p := ghost i.2.2
abbrev fake (t:ℕ) (i:Tag q a p) := Cell 0 t (toy i)

theorem fake_low (h t:ℕ) (u:(2:ℤ)^(h/2)∣((loc v).2:ℤ)-(loc i).2) :
    (2:ℤ)^h∣fake t v - fake t i := by
  apply weave_deep _ _ _ u
  simp [toy,ghost]

theorem same_tags (hq:q.Prime) (bound:2^(d+1)≤q^l) (ne:i≠v)
    (H:shownAt l d i v f)
    (O:channel p (n+1) (loc i).2 (loc v).2 (loc f).2
      (↑i.1.val+(p:ℤ)*X) (↑v.1.val+(p:ℤ)*Y) (↑f.1.val+(p:ℤ)*Z))
    (e:i.1=v.1) : i.1=f.1 := by
  by_contra no
  have pay := take_digit O
  simp only [area,←e,sub_self,zero_mul,sub_zero] at pay
  have dv : (p:ℤ)∣((loc v).2:ℤ)-(loc i).2 := by
    have x := i.1.isLt
    have y := f.1.isLt
    have g : i.1.val≠f.1.val := fun h => no (Fin.ext h)
    rcases (show (f.1.val:ℤ)-i.1.val=1 ∨ (f.1.val:ℤ)-i.1.val= -1 by omega) with u|u <;>
      rw [u] at pay <;> simpa only [mul_neg_one,mul_one,dvd_neg] using pay
  exact no (matching hq bound ne H e
    ((Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr dv)).eq_of_lt_of_lt i.2.2.isLt v.2.2.isLt)).1

theorem repeated (hq:q.Prime) (bound:2^(h/2+1)≤q^l) (ne:i≠v)
    (H:shownAt l (h/2) i v f) (e:i.1=v.1) (rep:toy i=toy v) :
    Agree h (fake t i) (fake t v) (fake t f) := by
  have r : (loc i).2=(loc v).2 := congrArg col rep
  exact ⟨fake_low h t (by rw [r];simp),fake_low h t (matching hq bound ne H e r).2⟩

theorem fake_ok (hq:q.Prime) (bound:2^(h/2+1)≤q^l) (iv:i≠v) (if':i≠f) (vf:v≠f)
    (H:shownAt l (h/2) i v f) (e:i.1=v.1) (g:i.1=f.1) :
    (toy i≠toy v ∧ toy i≠toy f ∧ toy v≠toy f) ∨ Agree h (fake t i) (fake t v) (fake t f) := by
  by_cases r:toy i=toy v
  · exact .inr (repeated hq bound iv H e r)
  by_cases u:toy v=toy f
  · exact .inr (repeated (t:=t) hq bound vf H.rotate (e.symm.trans g) u).rotate.rotate
  by_cases z:toy f=toy i
  · exact .inr (repeated (t:=t) hq bound if'.symm H.rotate.rotate g.symm z).rotate
  exact .inl ⟨r,Ne.symm z,u⟩

#print axioms fake_ok
end Torus.PairCode
