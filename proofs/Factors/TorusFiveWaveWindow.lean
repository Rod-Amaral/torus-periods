import TorusFiveWaveBeyond
namespace Torus.Bridge
variable {q p : ℕ}

def prediction (q p:ℕ) := q^(1+Nat.clog q (p+1))*p^(if p<2*q then 3 else 2 : ℕ)

theorem outside_window (hq:q.Prime) (hp:p.Prime) (large : 43≤q) (lt:q<p)
    (out : p<2*q ∨ 4*q≤p ∨ 36^3*q^2≤(p-2*q)^3) :
    exactFormula (q*p)=prediction q p := by
  unfold prediction
  by_cases near : p<2*q
  · have lg : Nat.clog q (p+1)=2 := by
      have w := (Nat.clog_le_iff_le_pow hq.one_lt (x:=p+1) (y:=2)).mpr (by nlinarith)
      have v := Nat.clog_le_iff_le_pow hq.one_lt (x:=p+1) (y:=1)
      rw [pow_one] at v
      omega
    rw [Strips.nearby hq hp large lt near,lg,ite_eq_left near,mul_pow]
  rw [ite_eq_right near]
  rcases out with h|h|h
  · exact (near h).elim
  · exact wide hq hp (by omega) h
  by_cases d : 4*q≤p
  · exact wide hq hp (by omega) d
  have far : 2*q<p := by
    by_contra! e
    rw [Nat.sub_eq_zero_of_le e] at h
    have := Nat.pow_pos hq.pos (n:=2)
    norm_num at h
    omega
  apply beyond hq hp (by omega) far
  calc
    _ ≤ 2*(152*q)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    _ < 36^3*q^2 := by nlinarith [Nat.pow_pos hq.pos (n:=2)]
    _ ≤ _ := h.trans (Nat.pow_le_pow_left (by omega) _)

theorem fixed_margin {k : ℕ} (margin : 2*q*k+q≤p*k) (large : 36^3*k^3≤q) :
    36^3*q^2≤(p-2*q)^3 := by
  by_cases h : k=0
  · subst k
    simp at margin
    simp [margin]
  have ok : q≤(p-2*q)*k := by rw [Nat.sub_mul];omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.pos_of_ne_zero h) (n:=3))
  calc
    _ = 36^3*k^3*q^2 := by ring
    _ ≤ q*q^2 := Nat.mul_le_mul_right _ large
    _ = q^3 := by ring
    _ ≤ ((p-2*q)*k)^3 := Nat.pow_le_pow_left ok _
    _ = _ := mul_pow _ _ _

theorem outside_iff (hq:q.Prime) (hp:p.Prime) (large : 43≤q) (lt:q<p)
    (out : p<2*q ∨ 4*q≤p ∨ 36^3*q^2≤(p-2*q)^3) (M:ℕ) :
    SetPeriod (q*p) M ↔ 0<M ∧ prediction q p ∣ M := by
  rw [period_iff_formula_dvd (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)),
    outside_window hq hp large lt out]

theorem outside_least (hq:q.Prime) (hp:p.Prime) (large : 43≤q) (lt:q<p)
    (out : p<2*q ∨ 4*q≤p ∨ 36^3*q^2≤(p-2*q)^3) :
    IsLeast {M | SetPeriod (q*p) M} (prediction q p) ∧
    ∀ M, SetPeriod (q*p) M → prediction q p ∣ M := by
  rw [←outside_window hq hp large lt out]
  exact all_widths _ (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos))

#print axioms outside_window
#print axioms fixed_margin
#print axioms outside_iff
#print axioms outside_least
end Torus.Bridge
