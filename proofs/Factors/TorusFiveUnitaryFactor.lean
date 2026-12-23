import TorusCoprimePeriods

/-! Useful forms of the descent theorem in TorusCoprimePeriods. -/
namespace Torus
variable {r d M : ℕ}

theorem coprime_period_dvd (hd : 1 < d) (hr : 0 < r) (co : d.Coprime r) :
    exactFormula d ∣ exactFormula (d*r) := by
  have hm := hd.trans_le (Nat.le_mul_of_pos_right d hr)
  exact (all_widths d hd).2 _ (coprime_period_left hd hr co (all_widths _ hm).1.1)

theorem coprime_product_all (hd : 1 < d) (hr : 1 < r) (co : d.Coprime r)
    (h : SetPeriod (d*r) M) : exactFormula d * exactFormula r ∣ M := by
  have hm := hd.trans_le (Nat.le_mul_of_pos_right d (Nat.zero_lt_of_lt hr))
  exact (period_coprime_dvd hd hr co).trans ((all_widths _ hm).2 _ h)

#print axioms coprime_period_dvd
#print axioms coprime_product_all
end Torus
