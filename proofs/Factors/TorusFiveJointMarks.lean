import TorusFiveJointPrefix
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

abbrev Tag (q a p:ℕ) := Fin 2 × Fin (q^a) × Fin p
def loc (i:Tag q a p) : ℕ×ℕ := (i.2.1.val,i.2.2.val)
def flag (i:Tag q a p) : Point :=
  component q (loc i).1 i.1.val (main q a (loc i))
def track (t n:ℕ) (i:Tag q a p) : Point :=
  component p (loc i).2 i.1.val (sequence q p t n 0 (loc i) 4)
abbrev flagged (i v f:Tag q a p) :=
  Flat ((q:ℤ)^a) ((q:ℤ)^(3*a-1)) (flag i) (flag v) (flag f)
abbrev other (t n:ℕ) (i v f:Tag q a p) :=
  Flat (↑p) ((p:ℤ)^(2*t*4+n+1)) (track t n i) (track t n v) (track t n f)

variable {i v f:Tag q a p}

theorem loc_ne (ne:i≠v) (e:i.1=v.1) : loc i≠loc v := fun h =>
  ne (Prod.ext e (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))))

theorem flag_force (hq:q.Prime) (ha:0<a) (ne:i≠v)
    (H:flagged i v f) (e:i.1=v.1) (g:(loc i).2=(loc v).2) : i.1=f.1 := by
  by_contra no
  apply exclude (s:=0) (T:=1) hq (by omega) (by omega : 1≤3*a-1) _ _ _ _ H
  · simp
  · intro d
    have x := (mod_nat.mp (show (q:ℤ)^a ∣ ((loc v).1:ℤ)-(loc i).1 from d)).eq_of_lt_of_lt
      i.2.1.isLt v.2.1.isLt
    exact loc_ne ne e (Prod.ext x g)
  · intro h
    rw [pow_one] at h
    have t : (i.1.val:ℤ) ≡ f.1.val [ZMOD q] :=
      low.symm.trans ((Int.modEq_iff_dvd.mpr h).trans low)
    exact no (Fin.ext ((Int.natCast_modEq_iff.mp t).eq_of_lt_of_lt
      (i.1.isLt.trans_le hq.two_le) (f.1.isLt.trans_le hq.two_le)))
  intro u _ hu dx
  have c : common q u (loc i) (loc v) := ⟨dx,by rw [g];simp⟩
  refine ⟨by omega,?_⟩
  simp only [flag,component,←e,add_sub_add_left_eq_sub,←mul_sub,pow_succ']
  exact mul_dvd_mul_left _ ((pow_dvd_pow _ (by omega : u≤3*u)).trans (c.big hq.pos a))

theorem both_flags (hq:q.Prime) (ha:0<a) (ne:i≠v) (H:flagged i v f)
    (O:other t n i v f) (e:i.1=v.1) : i.1=f.1 := by
  by_contra no
  have pay := take_digit O
  simp only [area,←e,sub_self,zero_mul,sub_zero] at pay
  have dv : (p:ℤ)∣((loc v).2:ℤ)-(loc i).2 := by
    have x := i.1.isLt
    have y := f.1.isLt
    have g : i.1.val≠f.1.val := fun h => no (Fin.ext h)
    rcases (show (f.1.val:ℤ)-i.1.val=1 ∨ (f.1.val:ℤ)-i.1.val= -1 by omega) with u|u <;>
      rw [u] at pay <;> simpa only [mul_neg_one,mul_one,dvd_neg] using pay
  exact no (flag_force hq ha ne H e
    ((Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr dv)).eq_of_lt_of_lt i.2.2.isLt v.2.2.isLt))

#print axioms both_flags
end Torus.PairCode
