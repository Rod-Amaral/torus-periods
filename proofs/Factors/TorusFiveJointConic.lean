import TorusFiveJointPair
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}

theorem Sheet.parabola (hq:q.Prime) (H:Sheet q a A B C)
    (x:A.1<q^a) (y:B.1<q^a)
    (xy:A.1%q≠B.1%q) (xz:A.1%q≠C.1%q) (yz:B.1%q≠C.1%q) : False := by
  cases a with
  | zero =>
    rw [pow_zero] at x y
    exact xy (by rw [show A.1=B.1 by omega])
  | succ a =>
    have u (A:ℕ×ℕ) : main q (a+1) A ≡ (A.1:ℤ)^2 [ZMOD q] := by
      rw [main,row]
      exact (low_dvd (dvd_pow_self _ (by decide : (3:ℕ)≠0))).trans
        ((low_dvd (dvd_pow_self _ (by decide : (2:ℕ)≠0))).trans (digit_mod _ _))
    apply no_three hq (u A) (u B) (u C) _ xy xz yz
    obtain ⟨X,Y,Z,W,ex,ey,ez,ew,e⟩ := H
    have d := dvd_pow_self (q:ℤ) (by omega : a+1≠0)
    have f := dvd_pow_self (q:ℤ) (by omega : 3*(a+1)-2≠0)
    have v := ((ex.of_dvd d).mul (ew.of_dvd f)).sub ((ey.of_dvd f).mul (ez.of_dvd d))
    rw [e,sub_self] at v
    exact Int.modEq_zero_iff_dvd.mp v.symm

theorem Trace.parabola (hq:q.Prime) (T:Trace q (b+1) A B C)
    (e:A.1%q=B.1%q) (f:A.1%q=C.1%q)
    (xy:A.2%q≠B.2%q) (xz:A.2%q≠C.2%q) (yz:B.2%q≠C.2%q) : False := by
  let V (A:ℕ×ℕ) := digit q (A.2%q)+(q:ℤ)^3*aux q b (tail q A)
  have v (U:ℕ×ℕ) : V U ≡ (U.2:ℤ)^2 [ZMOD q] :=
    (low_dvd (dvd_pow_self _ (by decide : (3:ℕ)≠0))).trans (digit_mod _ _)
  have h (U:ℕ×ℕ) : aux q (b+1) U=↑(U.1%q)+(q:ℤ)*V U := by
    unfold V
    rw [aux,side]
    ring
  apply no_three hq (v A) (v B) (v C) _ xy xz yz
  unfold Trace area at T
  rw [h A,h B,h C,←e,←f] at T
  have zero : area A.2 B.2 C.2 (V A) (V B) (V C)=0 := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hq.ne_zero)
    unfold area
    linear_combination T
  rw [zero];exact dvd_zero _

theorem Sheet.first (hq:q.Prime) (odd:2<q) (H:Sheet q a A B C)
    (x:A.1<q^a) (y:B.1<q^a) (ne:A≠B) (T:Trace q (b+1) A B C)
    (e:A.1%q=B.1%q) : A.1%q=C.1%q := by
  by_contra v
  exact v (H.force hq odd x y ne (T.join hq e v) (.inr T)).low.1

theorem Sheet.second (hq:q.Prime) (odd:2<q) (H:Sheet q a A B C)
    (x:A.1<q^a) (y:B.1<q^a) (ne:A≠B) (T:Trace q (b+1) A B C)
    (e:A.1%q=B.1%q) (f:A.2%q=B.2%q) : A.2%q=C.2%q :=
  (H.force hq odd x y ne ⟨one_dvd e,one_dvd f⟩ (.inr T)).low.2

#print axioms Trace.parabola
#print axioms Sheet.first
end Torus.PairCode
