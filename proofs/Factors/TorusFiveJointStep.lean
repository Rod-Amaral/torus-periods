import TorusFiveJointConic
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}

theorem Sheet.rotate (H:Sheet q a A B C) : Sheet q a B C A := Flat.rotate H

theorem same_three {x y z:ℕ} (a:x=y→x=z) (b:y=z→y=x) (c:z=x→z=y)
    (u:x≠y→x≠z→y≠z→False) : x=y ∧ x=z := by
  by_cases e:x=y
  · exact ⟨e,a e⟩
  have n : y≠z := fun h => e (b h).symm
  exact (u e (fun g => n (c g.symm).symm) n).elim

theorem Sheet.sync (hq:q.Prime) (odd:2<q) (H:Sheet q a A B C)
    (x:A.1<q^a) (y:B.1<q^a) (z:C.1<q^a) (ab:A≠B) (ac:A≠C) (bc:B≠C)
    (T:Trace q (b+1) A B C) :
    common q 1 A B ∧ common q 1 A C := by
  obtain ⟨e,f⟩ := same_three (H.first hq odd x y ab T)
    (H.rotate.first hq odd y z bc T.rotate)
    (H.rotate.rotate.first hq odd z x ac.symm T.rotate.rotate)
    (H.parabola hq x y)
  obtain ⟨g,u⟩ := same_three (H.second hq odd x y ab T e)
    (H.rotate.second hq odd y z bc T.rotate (e.symm.trans f))
    (H.rotate.rotate.second hq odd z x ac.symm T.rotate.rotate f.symm)
    (T.parabola hq e f)
  exact ⟨⟨one_dvd e,one_dvd g⟩,⟨one_dvd f,one_dvd u⟩⟩

theorem common.chart_diff (v:common q 1 A B) (a:ℕ) :
    main q (a+1) B-main q (a+1) A=(q:ℤ)^3*(main q a (tail q B)-main q a (tail q A)) := by
  have e : row q B=row q A := by simp [row,v.low.1,v.low.2]
  rw [main,main,e,add_sub_add_left_eq_sub,mul_sub]

theorem common.aux_diff (v:common q 1 A B) (b:ℕ) :
    aux q (b+1) B-aux q (b+1) A=(q:ℤ)^4*(aux q b (tail q B)-aux q b (tail q A)) := by
  have e : side q B=side q A := by simp [side,v.low.1,v.low.2]
  rw [aux,aux,e,add_sub_add_left_eq_sub,mul_sub]

theorem Sheet.down (hq:0<q) (H:Sheet q a A B C) (v:common q 1 A B) (w:common q 1 A C) :
    Sheet q (a-1) (tail q A) (tail q B) (tail q C) := by
  rcases Nat.lt_or_ge a 2 with s|s
  · rw [show a-1=0 by omega,Sheet]
    exact ⟨0,0,0,0,by simp [Int.modEq_iff_dvd],by simp [Int.modEq_iff_dvd],
      by simp [Int.modEq_iff_dvd],by simp [Int.modEq_iff_dvd],rfl⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
  rw [Sheet,pow_succ',show 3*(m+1)-2=3+(3*m-2) by omega,pow_add] at H
  rw [show m.succ-1=m by omega,Sheet]
  exact shrink (Int.natCast_ne_zero.mpr hq.ne') (by positivity : (q:ℤ)^3 ≠ 0) H
    (diff_digit v.low.1.symm) (v.chart_diff m) (diff_digit w.low.1.symm) (w.chart_diff m)

theorem Trace.down (hq:0<q) (T:Trace q (b+1) A B C) (v:common q 1 A B) (w:common q 1 A C) :
    Trace q b (tail q A) (tail q B) (tail q C) := by
  unfold Trace area at *
  rw [v.aux_diff,w.aux_diff,diff_digit v.low.2.symm,diff_digit w.low.2.symm] at T
  apply mul_left_cancel₀ (by positivity : (q:ℤ)^5≠0)
  simp only [tail] at T ⊢
  linear_combination T

#print axioms Sheet.sync
#print axioms Trace.down
end Torus.PairCode
