import TorusFiveOrbitPeriod
import TorusFiveRepeatRange

namespace Torus.Bridge
variable {q p : ℕ}

def productRule (q p:ℕ) : ℕ :=
  if q=p then q^5 else if q=2 then 2^(Nat.clog 2 (p+1))*p^2 else prediction q p

theorem product_rule (hq:q.Prime) (hp:p.Prime) (le:q≤p) (large:6400000000≤q*p) :
    exactFormula (q*p)=productRule q p := by
  unfold productRule
  have sm : 25≤q ∨ 12*q+4≤p := by
    by_contra! h
    have := Nat.mul_le_mul (show q≤24 by omega) (show p≤291 by omega)
    omega
  by_cases same:q=p
  · subst p
    have odd : 2<q := by omega
    rw [ite_eq_left rfl,←sq]
    exact formula_odd_square q hq odd
  rw [ite_eq_right same]
  have lt : q<p := by omega
  by_cases two:q=2
  · subst q
    rw [ite_eq_left rfl]
    simpa using formula_binary_prime (a:=1) Nat.one_pos hp (by omega) (by rw [pow_one];omega)
  rw [ite_eq_right two]
  by_cases high : 40000≤q
  · exact semiprime hq hp high lt
  have far : 4*q≤p := by
    by_contra! h
    have := Nat.mul_le_mul (show q≤39999 by omega) (show p≤159999 by omega)
    omega
  unfold prediction
  rw [ite_eq_right (by omega : ¬p<2*q)]
  rcases sm with l|r
  · exact wide hq hp l far
  have g := Linear.formula hq Nat.one_pos hp (Or.inr r) (by rw [pow_one];omega)
  have odd : 2<q := lt_of_le_of_ne hq.two_le (Ne.symm two)
  rw [pow_one,formula_odd_prime q hq odd,←pow_add] at g
  have := Nat.clog_pos hq.one_lt (show 1<p+1 by omega)
  rw [show 1+Nat.clog q (p+1)=2+(Nat.clog q (p+1)-1) by omega]
  exact g

theorem product_iff (hq:q.Prime) (hp:p.Prime) (le:q≤p) (large:6400000000≤q*p) (M:ℕ) :
    SetPeriod (q*p) M ↔ 0<M ∧ productRule q p ∣ M := by
  rw [period_iff_formula_dvd (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)),
    product_rule hq hp le large]

theorem product_least (hq:q.Prime) (hp:p.Prime) (le:q≤p) (large:6400000000≤q*p) :
    IsLeast {M | SetPeriod (q*p) M} (productRule q p) ∧
    ∀ M, SetPeriod (q*p) M → productRule q p ∣ M := by
  rw [←product_rule hq hp le large]
  exact all_widths _ (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos))

#print axioms product_rule
#print axioms product_iff
#print axioms product_least
end Torus.Bridge
