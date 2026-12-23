import TorusFiveGlobalStream
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

variable {i v f:Tag q a p}

def label (d:ℕ) (i:Tag q a p) : ℕ := i.1.val+2*((loc i).2%2^d)
def marked (l d:ℕ) (i:Tag q a p) : Point :=
  ((loc i).1,↑(label d i)+(q:ℤ)^l*main q a (loc i))
abbrev shownAt (l d:ℕ) (i v f:Tag q a p) :=
  Flat ((q:ℤ)^a) ((q:ℤ)^(l+(3*a-2))) (marked l d i) (marked l d v) (marked l d f)

theorem label_small (bound:2^(d+1)≤q^l) (i:Tag q a p) : label d i<q^l := by
  apply lt_of_lt_of_le _ bound
  rw [pow_succ]
  unfold label
  have := Nat.mod_lt (loc i).2 (by positivity:0<2^d)
  have := i.1.isLt
  omega

theorem matching (hq:q.Prime) (bound:2^(d+1)≤q^l) (ne:i≠v)
    (H:shownAt l d i v f) (e:i.1=v.1) (g:(loc i).2=(loc v).2) :
    i.1=f.1 ∧ (2:ℤ)^d∣((loc f).2:ℤ)-(loc i).2 := by
  have u : label d i=label d v := by rw [label,label,e,g]
  have z : label d i=label d f := by
    by_contra no
    apply exclude (s:=0) (T:=l) hq (by omega) (by omega : l≤l+(3*a-2)) _ _ _ _ H
    · simp
    · intro w
      have x := (mod_nat.mp (show (q:ℤ)^a ∣ ((loc v).1:ℤ)-(loc i).1 from w)).eq_of_lt_of_lt
        i.2.1.isLt v.2.1.isLt
      exact loc_ne ne e (Prod.ext x g)
    · intro w
      have t : (↑(label d i):ℤ) ≡ label d f [ZMOD (q:ℤ)^l] :=
        low.symm.trans ((Int.modEq_iff_dvd.mpr w).trans low)
      exact no ((mod_nat.mp (Int.modEq_iff_dvd.mp t)).eq_of_lt_of_lt
        (label_small bound i) (label_small bound f))
    intro j _ hj dx
    have c : common q j (loc i) (loc v) := ⟨dx,by rw [g];simp⟩
    refine ⟨by omega,?_⟩
    simp only [marked,←u,add_sub_add_left_eq_sub,←mul_sub,add_comm j l,pow_add]
    exact mul_dvd_mul_left _ ((pow_dvd_pow _ (by omega : j≤3*j)).trans (c.big hq.pos a))
  unfold label at z
  have := i.1.isLt
  have := f.1.isLt
  exact ⟨Fin.ext (by omega),mod_nat.mpr (show (loc i).2%2^d=(loc f).2%2^d by omega)⟩

#print axioms matching
end Torus.PairCode
