import TorusFiveJointBase
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}

theorem decode {x y:ℕ} (hq:q.Prime) (odd:2<q)
    (e:digit q (x%q) ≡ digit q (y%q) [ZMOD (q:ℤ)^2]) : x%q=y%q := by
  by_contra ne
  apply separates (a:=0) hq ne
  rw [show stride q-1=2 by simp [stride,odd.ne']]
  simpa [encode] using Int.modEq_iff_dvd.mp e.symm

theorem residue_eq {x y:ℕ} (hp:0<q)
    (e:(↑(x%q):ℤ) ≡ ↑(y%q) [ZMOD q]) : x%q=y%q :=
  (Int.natCast_modEq_iff.mp e).eq_of_lt_of_lt (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)

theorem read_row (hq:q.Prime) (odd:2<q)
    (e:main q (a+1) A ≡ main q (a+1) B [ZMOD (q:ℤ)^2]) :
    A.1%q=B.1%q := by
  have sm (i:ℕ×ℕ) : main q (a+1) i ≡ digit q (i.1%q) [ZMOD (q:ℤ)^2] := by
    rw [main,row]
    exact (low_dvd (pow_dvd_pow _ (by decide : 2≤3))).trans low
  exact decode hq odd ((sm A).symm.trans (e.trans (sm B)))

theorem read_main (hq:q.Prime) (odd:2<q)
    (e:main q (a+1) A ≡ main q (a+1) B [ZMOD (q:ℤ)^3]) :
    A.1%q=B.1%q ∧ A.2%q=B.2%q := by
  have u := read_row hq odd (e.of_dvd (pow_dvd_pow _ (by decide : 2≤3)))
  have d : row q A ≡ row q B [ZMOD (q:ℤ)^3] := by
    rw [main,main] at e
    exact low.symm.trans (e.trans low)
  refine ⟨u,residue_eq hq.pos ?_⟩
  rw [row,row,u,Int.modEq_iff_dvd,add_sub_add_left_eq_sub,←mul_sub,pow_succ,
    Int.mul_dvd_mul_iff_left (by have := hq.pos; positivity)] at d
  exact Int.modEq_iff_dvd.mpr d

theorem side_start (q b:ℕ) (A:ℕ×ℕ) :
    aux q (b+1) A ≡ ↑(A.1%q) [ZMOD q] := by
  rw [aux,side]
  exact (low_dvd (dvd_pow_self _ (by decide : (4:ℕ)≠0))).trans low

theorem read_aux (hq:q.Prime) (odd:2<q)
    (e:aux q (b+1) A ≡ aux q (b+1) B [ZMOD (q:ℤ)^3]) :
    A.1%q=B.1%q ∧ A.2%q=B.2%q := by
  have u := residue_eq hq.pos ((side_start _ _ _).symm.trans
    ((e.of_dvd (dvd_pow_self _ (by decide : (3:ℕ)≠0))).trans (side_start _ _ _)))
  have d : side q A ≡ side q B [ZMOD (q:ℤ)^3] := by
    rw [aux,aux] at e
    exact (low_dvd (pow_dvd_pow _ (by decide : 3≤4))).symm.trans
      (e.trans (low_dvd (pow_dvd_pow _ (by decide : 3≤4))))
  refine ⟨u,decode hq odd ?_⟩
  rw [side,side,u,Int.modEq_iff_dvd,add_sub_add_left_eq_sub,←mul_sub,pow_succ' _ 2,
    Int.mul_dvd_mul_iff_left (by have := hq.pos; positivity)] at d
  exact Int.modEq_iff_dvd.mpr d

#print axioms read_main
#print axioms read_aux
end Torus.PairCode
